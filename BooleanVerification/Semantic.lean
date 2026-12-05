import BooleanVerification.Circuit
import BooleanVerification.Vectors
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

set_option warningAsError true
open scoped BigOperators

namespace BooleanVerification

abbrev Certificate (g : ℕ) (ι : Type) := Fin g → Vector ι

/-- A scalar request is an integer, a squared norm, or an inner product. -/
inductive Scalar (ι : Type) where
  | literal (z : ℤ)
  | norm (w : Vector ι)
  | dot (u v : Vector ι)
  | add (a b : Scalar ι)
  | sub (a b : Scalar ι)

abbrev Test (ι : Type) := List (Scalar ι × Scalar ι)

namespace Scalar

variable {ι : Type} [Fintype ι]

def value : Scalar ι → ℤ
  | .literal z => z
  | .norm w => Vector.norm w
  | .dot u v => Vector.dot u v
  | .add a b => value a + value b
  | .sub a b => value a - value b

end Scalar

namespace Test

variable {ι : Type} [Fintype ι]

def passes (t : Test ι) : Bool :=
  t.all fun (a, b) => decide (a.value = b.value)

@[simp] theorem passes_nil : passes ([] : Test ι) = true := rfl

@[simp] theorem passes_cons (a b : Scalar ι) (t : Test ι) :
    passes ((a, b) :: t) = true ↔ a.value = b.value ∧ passes t = true := by
  simp [passes]

end Test

section Layout

variable {n g : ℕ} {ι : Type}

/-- A missing assignment label represents a fictitious coordinate. -/
abbrev Layout (n : ℕ) (ι : Type) := ι → Option (Assignment n)

def Layout.genuine (L : Layout n ι) (i : ι) : Bool := (L i).isSome

def Layout.lift (L : Layout n ι) (f : Assignment n → Bool) : Vector ι :=
  fun i => match L i with
    | none => 0
    | some x => bit (f x)

def Layout.anchor (L : Layout n ι) : Vector ι := fun i => bit (L.genuine i)

def Layout.dense : Layout n (Assignment n) := some

def Layout.padded {κ : Type} : Layout n (Assignment n ⊕ κ) :=
  Sum.elim some (fun _ => none)

def truth (C : Circuit n g) (L : Layout n ι) (i : Fin g) : Vector ι :=
  L.lift fun x => C.eval x i

theorem lift_boolean (L : Layout n ι) (f : Assignment n → Bool) :
    Vector.BooleanOn L.genuine (L.lift f) := by
  constructor
  · intro i
    cases h : L i with
    | none => simp [Layout.lift, h]
    | some x => exact (by simpa [Layout.lift, h] using bit_boolean (f x))
  · intro i hi
    cases h : L i <;> simp_all [Layout.genuine, Layout.lift]

end Layout

section Checks

variable {n g : ℕ} {ι : Type} [Fintype ι]

def massRequest (L : Layout n ι) (w : Vector ι) : Scalar ι := .dot w L.anchor

def gateTest (C : Circuit n g) (L : Layout n ι) (W : Certificate g ι) (i : Fin g) : Test ι :=
  let w := W i
  let zero := Scalar.literal 0
  match C.gate i with
  | .input b => [(.norm (w - L.lift (fun x => x b)), zero)]
  | .constant b => [(.norm (w - fun a => bit b * L.anchor a), zero)]
  | .not j => [(.norm (w + W (Circuit.before i j) - L.anchor), zero)]
  | .and l r =>
    let u := W (Circuit.before i l)
    let v := W (Circuit.before i r)
    [(.norm w, massRequest L w), (.dot w u, massRequest L w),
      (.dot w v, massRequest L w), (massRequest L w, .dot u v)]
  | .or l r =>
    let u := W (Circuit.before i l)
    let v := W (Circuit.before i r)
    [(.norm w, massRequest L w), (.dot w u, massRequest L u),
      (.dot w v, massRequest L v),
      (massRequest L w, .sub (.add (massRequest L u) (massRequest L v)) (.dot u v))]

def gateTests (C : Circuit n g) (L : Layout n ι) (W : Certificate g ι) : Test ι :=
  (List.ofFn (gateTest C L W)).flatten

def outputTest (C : Circuit n g) (W : Certificate g ι) : Test ι :=
  [(.norm (W C.output), .literal 0)]

def accepts (C : Circuit n g) (L : Layout n ι) (W : Certificate g ι) : Bool :=
  (gateTests C L W).passes

def acceptsZero (C : Circuit n g) (L : Layout n ι) (W : Certificate g ι) : Bool :=
  (gateTests C L W ++ outputTest C W).passes

theorem accepts_iff (C : Circuit n g) (L : Layout n ι) (W : Certificate g ι) :
    accepts C L W = true ↔ ∀ i, (gateTest C L W i).passes = true := by
  simp [accepts, gateTests, Test.passes, List.all_eq_true, List.mem_flatten]

theorem acceptsZero_iff (C : Circuit n g) (L : Layout n ι) (W : Certificate g ι) :
    acceptsZero C L W = true ↔ accepts C L W = true ∧ W C.output = 0 := by
  simp [acceptsZero, accepts, Test.passes, Scalar.value, outputTest, Vector.output_consistency]

/-- Only previously certified children are used to obtain the local equivalence. -/
theorem gate_correct (C : Circuit n g) (L : Layout n ι) (W : Certificate g ι) (i : Fin g)
    (earlier : ∀ j : Fin i.val, W (Circuit.before i j) = truth C L (Circuit.before i j)) :
    (gateTest C L W i).passes = true ↔ W i = truth C L i := by
  have children (j : Fin i.val) := (earlier j)
  have boolean (j : Fin i.val) : Vector.BooleanOn L.genuine (W (Circuit.before i j)) := by
    rw [children j]
    exact lift_boolean _ _
  cases hg : C.gate i with
  | input b =>
    have ht : truth C L i = L.lift (fun x => x b) := by
      funext a
      cases h : L a <;> simp [truth, Layout.lift, h, Circuit.eval.eq_def C _ i, hg]
    simpa [gateTest, hg, Scalar.value, ht] using
      Vector.input_consistency (W i) (L.lift (fun x => x b))
  | constant b =>
    have ht : truth C L i = fun a => bit b * L.anchor a := by
      funext a
      cases h : L a <;> simp [truth, Layout.lift, Layout.anchor, Layout.genuine, h,
        Circuit.eval.eq_def C _ i, hg]
    simpa [gateTest, hg, Scalar.value, ht, Layout.anchor] using
      Vector.constant_consistency L.genuine (W i) b
  | not j =>
    have ht : truth C L i = fun a => bit (L.genuine a) - W (Circuit.before i j) a := by
      funext a
      rw [children j]
      cases h : L a <;> simp [truth, Layout.lift, Layout.genuine, h,
        Circuit.eval.eq_def C _ i, hg, bit_not]
    simpa [gateTest, hg, Scalar.value, ht, Layout.anchor] using
      Vector.not_consistency L.genuine (W (Circuit.before i j)) (W i)
  | and l r =>
    have ht : truth C L i = fun a => W (Circuit.before i l) a * W (Circuit.before i r) a := by
      funext a
      rw [children l, children r]
      cases h : L a <;> simp [truth, Layout.lift, h, Circuit.eval.eq_def C _ i, hg, bit_and]
    simpa [gateTest, hg, Scalar.value, massRequest, Layout.anchor, Vector.mass, ht] using
      Vector.and_consistency L.genuine _ _ (W i) (boolean l) (boolean r)
  | or l r =>
    have ht : truth C L i = fun a =>
        W (Circuit.before i l) a + W (Circuit.before i r) a -
          W (Circuit.before i l) a * W (Circuit.before i r) a := by
      funext a
      rw [children l, children r]
      cases h : L a <;> simp [truth, Layout.lift, h, Circuit.eval.eq_def C _ i, hg, bit_or]
    simpa [gateTest, hg, Scalar.value, massRequest, Layout.anchor, Vector.mass, ht] using
      Vector.or_consistency L.genuine _ _ (W i) (boolean l) (boolean r)

theorem soundness (C : Circuit n g) (L : Layout n ι) (W : Certificate g ι)
    (h : accepts C L W = true) : ∀ i, W i = truth C L i := by
  intro i
  induction i using (measure (fun j : Fin g => j.val)).wf.induction with
  | h i ih =>
    apply (gate_correct C L W i _).mp ((accepts_iff C L W).mp h i)
    intro j
    exact ih (Circuit.before i j) j.isLt

theorem completeness (C : Circuit n g) (L : Layout n ι) :
    accepts C L (truth C L) = true := by
  apply (accepts_iff C L _).mpr
  intro i
  exact (gate_correct C L _ i (fun _ => rfl)).mpr rfl

end Checks
end BooleanVerification
