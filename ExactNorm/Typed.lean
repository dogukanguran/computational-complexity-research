import BooleanVerification
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

set_option warningAsError true
open scoped BigOperators

namespace ExactNorm

abbrev Group (d : ℕ) := Fin d
abbrev Shape (d : ℕ) := Finset (Group d)
abbrev Width (d : ℕ) := Group d → ℕ

/-- Auxiliary points can be partial, so restriction works even at width zero. -/
abbrev Point {d : ℕ} (w : Width d) := (j : Group d) → Option (Fin (w j))

/-- A genuine coordinate contains exactly one position in each selected group. -/
abbrev Coord {d : ℕ} (w : Width d) (S : Shape d) :=
  (j : {j // j ∈ S}) → Fin (w j.val)

abbrev Table {d : ℕ} (w : Width d) (S : Shape d) := Coord w S → ℤ

def extend {d : ℕ} {w : Width d} {S : Shape d} (x : Coord w S) : Point w :=
  fun j => if h : j ∈ S then some (x ⟨j, h⟩) else none

def restrict {d : ℕ} {w : Width d} {S T : Shape d}
    (h : S ⊆ T) (x : Coord w T) : Coord w S :=
  fun j => x ⟨j, h j.property⟩

def Agrees {d : ℕ} {w : Width d} (S : Shape d) (x y : Point w) : Prop :=
  ∀ j ∈ S, x j = y j

theorem Agrees.mono {d : ℕ} {w : Width d} {S T : Shape d} {x y : Point w}
    (h : Agrees T x y) (sub : S ⊆ T) : Agrees S x y := fun j hj => h j (sub hj)

theorem extend_restrict {d : ℕ} {w : Width d} {S T : Shape d}
    (sub : S ⊆ T) (x : Coord w T) :
    Agrees S (extend (restrict sub x)) (extend x) := by
  intro j hj
  simp [extend, restrict, hj, sub hj]

inductive Instr {d : ℕ} (w : Width d) (k : ℕ) where
  | zero
  | scalar (z : ℤ)
  | var (j : Group d) (a : Fin (w j))
  | add (l r : Fin k)
  | mul (l r : Fin k)

def before {s : ℕ} (i : Fin s) (j : Fin i.val) : Fin s :=
  ⟨j.val, j.isLt.trans i.isLt⟩

structure Circuit {d : ℕ} (w : Width d) (s : ℕ) where
  shape : Fin s → Shape d
  code : (i : Fin s) → Instr w i.val
  typed : ∀ i, match code i with
    | .zero => True
    | .scalar _ => shape i = ∅
    | .var j _ => shape i = {j}
    | .add l r => shape (before i l) = shape i ∧ shape (before i r) = shape i
    | .mul l r => shape (before i l) ∪ shape (before i r) = shape i ∧
        Disjoint (shape (before i l)) (shape (before i r))
  output : Fin s
  full : shape output = Finset.univ

namespace Circuit

variable {d s : ℕ} {w : Width d} (C : Circuit w s)

def denote (x : Point w) (i : Fin s) : ℤ :=
  match C.code i with
  | .zero => 0
  | .scalar z => z
  | .var j a => if x j = some a then 1 else 0
  | .add l r => denote x (before i l) + denote x (before i r)
  | .mul l r => denote x (before i l) * denote x (before i r)
termination_by i.val
decreasing_by all_goals simp only [before]; exact Fin.isLt _

theorem denote_local (i : Fin s) (x y : Point w)
    (h : Agrees (C.shape i) x y) : C.denote x i = C.denote y i := by
  induction i using (measure (fun j : Fin s => j.val)).wf.induction with
  | h i ih =>
    have ht := C.typed i
    rw [denote.eq_def C x i, denote.eq_def C y i]
    cases he : C.code i <;> simp only [he] at ht ⊢
    case var j a =>
      rw [h j (by simp [ht])]
    case add l r =>
      rw [ih (before i l) l.isLt (by simpa [ht.1] using h),
          ih (before i r) r.isLt (by simpa [ht.2] using h)]
    case mul l r =>
      have hl : C.shape (before i l) ⊆ C.shape i := ht.1 ▸ Finset.subset_union_left
      have hr : C.shape (before i r) ⊆ C.shape i := ht.1 ▸ Finset.subset_union_right
      rw [ih (before i l) l.isLt (h.mono hl), ih (before i r) r.isLt (h.mono hr)]

def coeff (i : Fin s) : Table w (C.shape i) := fun x => C.denote (extend x) i

theorem add_shapes {i : Fin s} {l r : Fin i.val} (h : C.code i = .add l r) :
    C.shape (before i l) = C.shape i ∧ C.shape (before i r) = C.shape i := by
  simpa only [h] using C.typed i

theorem mul_shapes {i : Fin s} {l r : Fin i.val} (h : C.code i = .mul l r) :
    C.shape (before i l) ∪ C.shape (before i r) = C.shape i ∧
      Disjoint (C.shape (before i l)) (C.shape (before i r)) := by
  simpa only [h] using C.typed i

theorem coeff_add {i : Fin s} {l r : Fin i.val} (h : C.code i = .add l r)
    (hl : C.shape (before i l) ⊆ C.shape i) (hr : C.shape (before i r) ⊆ C.shape i)
    (x : Coord w (C.shape i)) :
    C.coeff i x =
      C.coeff (before i l) (restrict hl x) + C.coeff (before i r) (restrict hr x) := by
  unfold coeff
  rw [denote.eq_def C (extend x) i, h]
  rw [C.denote_local _ _ _ (extend_restrict hl x), C.denote_local _ _ _ (extend_restrict hr x)]

theorem coeff_mul {i : Fin s} {l r : Fin i.val} (h : C.code i = .mul l r)
    (hl : C.shape (before i l) ⊆ C.shape i) (hr : C.shape (before i r) ⊆ C.shape i)
    (x : Coord w (C.shape i)) :
    C.coeff i x =
      C.coeff (before i l) (restrict hl x) * C.coeff (before i r) (restrict hr x) := by
  unfold coeff
  rw [denote.eq_def C (extend x) i, h]
  rw [C.denote_local _ _ _ (extend_restrict hl x), C.denote_local _ _ _ (extend_restrict hr x)]

end Circuit
end ExactNorm
