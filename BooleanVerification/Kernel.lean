import BooleanVerification.Counting

set_option warningAsError true

namespace BooleanVerification

/-- An abstract squared-norm call. None is a cutoff or another failure. -/
abbrev NormKernel (ι : Type) := Vector ι → Option ℤ

namespace NormKernel

variable {ι : Type} [Fintype ι]

def Exact (K : NormKernel ι) : Prop :=
  ∀ w z, K w = some z → z = Vector.norm w

/-- Reference implementation on dense vectors. -/
def dense : NormKernel ι := fun w => some (Vector.norm w)

theorem dense_exact : Exact (dense : NormKernel ι) := by
  intro w z h
  simpa [dense] using h.symm

end NormKernel

namespace Scalar

variable {ι : Type}

def run (K : NormKernel ι) : Scalar ι → Option ℤ
  | .literal z => some z
  | .norm w => K w
  | .dot u v => do
    let joined ← K (u + v)
    let a ← K u
    let b ← K v
    return (joined - a - b) / 2
  | .add a b => do
    let v ← a.run K
    let w ← b.run K
    return v + w
  | .sub a b => do
    let v ← a.run K
    let w ← b.run K
    return v - w

theorem dot_failure (K : NormKernel ι) (u v : Vector ι)
    (h : K (u + v) = none ∨ K u = none ∨ K v = none) :
    (.dot u v : Scalar ι).run K = none := by
  rcases h with h | h | h
  · simp [run, h]
  · cases hj : K (u + v) <;> simp [run, hj, h]
  · cases hj : K (u + v) <;> cases hu : K u <;> simp [run, hj, hu, h]

variable [Fintype ι]

theorem run_exact (K : NormKernel ι) (hK : K.Exact) (a : Scalar ι) (z : ℤ)
    (h : a.run K = some z) : z = a.value := by
  induction a generalizing z with
  | literal v => simpa [run, value] using h.symm
  | norm w => exact hK _ _ h
  | dot u v =>
    cases hj : K (u + v) <;> cases hu : K u <;> cases hv : K v <;>
      simp [run, hj, hu, hv] at h
    subst z
    simp [value, hK _ _ hj, hK _ _ hu, hK _ _ hv, Vector.exact_half]
  | add a b ihA ihB =>
    cases ha : a.run K <;> cases hb : b.run K <;> simp [run, ha, hb] at h
    subst z
    simp [value, ihA _ ha, ihB _ hb]
  | sub a b ihA ihB =>
    cases ha : a.run K <;> cases hb : b.run K <;> simp [run, ha, hb] at h
    subst z
    simp [value, ihA _ ha, ihB _ hb]

@[simp] theorem run_dense (a : Scalar ι) : a.run NormKernel.dense = some a.value := by
  induction a <;> simp_all [run, value, NormKernel.dense, Vector.exact_half]

end Scalar

namespace Test

variable {ι : Type}

def run (K : NormKernel ι) : Test ι → Option Unit
  | [] => some ()
  | (a, b) :: t => do
    let v ← a.run K
    let w ← b.run K
    if v = w then run K t else none

theorem failure_left (K : NormKernel ι) (a b : Scalar ι) (t : Test ι)
    (h : a.run K = none) : run K ((a, b) :: t) = none := by
  simp [run, h]

theorem failure_right (K : NormKernel ι) (a b : Scalar ι) (t : Test ι)
    (h : b.run K = none) : run K ((a, b) :: t) = none := by
  cases ha : a.run K <;> simp [run, ha, h]

theorem failure_tail (K : NormKernel ι) (a b : Scalar ι) (t : Test ι)
    (h : run K t = none) : run K ((a, b) :: t) = none := by
  cases ha : a.run K <;> cases hb : b.run K <;> simp [run, ha, hb, h]

variable [Fintype ι]

theorem run_refines (K : NormKernel ι) (hK : K.Exact) (t : Test ι)
    (h : t.run K = some ()) : t.passes = true := by
  induction t with
  | nil => rfl
  | cons pair t ih =>
    obtain ⟨a, b⟩ := pair
    cases ha : a.run K <;> cases hb : b.run K <;> simp [run, ha, hb] at h
    rename_i v w
    by_cases he : v = w
    · simp [he] at h
      exact (passes_cons a b t).mpr
        ⟨(Scalar.run_exact K hK a v ha).symm.trans (he.trans (Scalar.run_exact K hK b w hb)), ih h⟩
    · simp [he] at h

theorem run_dense (t : Test ι) :
    t.run NormKernel.dense = some () ↔ t.passes = true := by
  induction t with
  | nil => simp [run]
  | cons pair t ih =>
    obtain ⟨a, b⟩ := pair
    by_cases h : a.value = b.value <;> simp [run, h, ih]

end Test

variable {n g : ℕ} {ι : Type} [Fintype ι]

def verifyWith (K : NormKernel ι) (C : Circuit n g) (L : Layout n ι)
    (W : Certificate g ι) (zeroOutput : Bool) : Option Unit :=
  (gateTests C L W ++ if zeroOutput then outputTest C W else []).run K

theorem verifier_refinement (K : NormKernel ι) (hK : K.Exact)
    (C : Circuit n g) (L : Layout n ι) (W : Certificate g ι) (zeroOutput : Bool)
    (h : verifyWith K C L W zeroOutput = some ()) :
    (if zeroOutput then acceptsZero C L W else accepts C L W) = true := by
  have ht := Test.run_refines K hK _ h
  cases zeroOutput <;> simpa [verifyWith, acceptsZero, accepts] using ht

/-- A successful run certifies every dense gate and then returns the output mass. -/
def countWith (K : NormKernel (Assignment n)) (C : Circuit n g)
    (W : Certificate g (Assignment n)) : Option ℤ := do
  verifyWith K C Layout.dense W false
  (massRequest Layout.dense (W C.output)).run K

theorem count_refinement (K : NormKernel (Assignment n)) (hK : K.Exact)
    (C : Circuit n g) (W : Certificate g (Assignment n)) (answer : ℤ)
    (h : countWith K C W = some answer) : answer = (count C : ℤ) := by
  cases hv : verifyWith K C Layout.dense W false with
  | none => simp [countWith, hv] at h
  | some ok =>
    cases ok
    have he := verifier_refinement K hK C Layout.dense W false hv
    have hm : (massRequest Layout.dense (W C.output)).run K = some answer := by
      simpa [countWith, hv] using h
    exact (Scalar.run_exact K hK _ _ hm).trans (exact_count C W he)

theorem verifier_dense_equivalence (C : Circuit n g) (L : Layout n ι)
    (W : Certificate g ι) (zeroOutput : Bool) :
    verifyWith NormKernel.dense C L W zeroOutput = some () ↔
      (if zeroOutput then acceptsZero C L W else accepts C L W) = true := by
  cases zeroOutput <;> simp [verifyWith, Test.run_dense, accepts, acceptsZero]

theorem count_dense_complete (C : Circuit n g) :
    countWith NormKernel.dense C (truth C Layout.dense) = some (count C : ℤ) := by
  have h := (verifier_dense_equivalence C Layout.dense _ false).mpr (completeness C _)
  simp [countWith, h, show (massRequest Layout.dense (truth C Layout.dense C.output)).value =
    (count C : ℤ) from truth_mass C]

end BooleanVerification
