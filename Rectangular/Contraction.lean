import Rectangular.Transforms

set_option warningAsError true
open scoped BigOperators Rectangular

namespace Rectangular

theorem mm_cast_int {I J K : Type} [Fintype J] (X : Mat ℤ I J) (Y : Mat ℤ J K) (p : I × K) :
    mm (fun q => (X q : ℚ)) (fun q => (Y q : ℚ)) p = ((mm X Y p : ℤ) : ℚ) := by
  unfold mm
  simp

/-- A rational rank witness is evaluated exactly. Correct results have denominator one. -/
def Plan.runInteger {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (plan : Plan ℚ I J K) (X : Mat ℤ I J) (Y : Mat ℤ J K) : Mat ℤ I K :=
  fun p => (plan.run (fun q => (X q : ℚ)) (fun q => (Y q : ℚ)) p).num

theorem Plan.runInteger_correct {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (plan : Plan ℚ I J K) (h : plan.Valid) (X : Mat ℤ I J) (Y : Mat ℤ J K) :
    plan.runInteger X Y = mm X Y := by
  funext p
  unfold Plan.runInteger
  rw [plan.correct h, mm_cast_int]
  simp

section Pair

variable {d : ℕ} {w : ExactNorm.Width d} (p q : ExactNorm.Term w)

abbrev AxisA := ExactNorm.Coord w (ExactNorm.Regions.a p.cut q.cut)
abbrev AxisB := ExactNorm.Coord w (ExactNorm.Regions.b p.cut q.cut)
abbrev AxisE := ExactNorm.Coord w (ExactNorm.Regions.c p.cut q.cut)
abbrev AxisC := ExactNorm.Coord w (ExactNorm.Regions.e p.cut q.cut)

structure PairPlan where
  left : Plan ℚ (AxisB p q) (AxisA p q) (AxisE p q)
  right : Plan ℚ (AxisB p q) (AxisC p q) (AxisE p q)

def PairPlan.Valid (P : PairPlan p q) : Prop := P.left.Valid ∧ P.right.Valid

def firstMatrix : Mat ℤ (AxisA p q) (AxisB p q) :=
  fun i => ExactNorm.first p q i.1 i.2

def secondMatrix : Mat ℤ (AxisE p q) (AxisC p q) :=
  fun i => ExactNorm.second p q i.1 i.2

def thirdMatrix : Mat ℤ (AxisA p q) (AxisE p q) :=
  fun i => ExactNorm.third p q i.1 i.2

def fourthMatrix : Mat ℤ (AxisB p q) (AxisC p q) :=
  fun i => ExactNorm.fourth p q i.1 i.2

def acceleratedPair (P : PairPlan p q) : ℤ :=
  let X := P.left.runInteger (trans (firstMatrix p q)) (thirdMatrix p q)
  let Y := P.right.runInteger (fourthMatrix p q) (trans (secondMatrix p q))
  ∑ j, ∑ k, X (j,k) * Y (j,k)

theorem accelerated_pair (P : PairPlan p q) (h : P.Valid p q) :
    acceleratedPair p q P = BooleanVerification.Vector.dot p.value q.value := by
  unfold acceleratedPair
  rw [P.left.runInteger_correct h.1,P.right.runInteger_correct h.2,← ExactNorm.outer_correct]
  unfold ExactNorm.outer
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

end Pair

section Norm

variable {d s : ℕ} {w : ExactNorm.Width d} (C : ExactNorm.Circuit w s)

abbrev Plans := (i j : C.Marker) → PairPlan (C.factors i) (C.factors j)
def Plans.Valid (P : Plans C) : Prop := ∀ i j, PairPlan.Valid _ _ (P i j)

def acceleratedNorm (P : Plans C) : ℤ :=
  ∑ i : C.Marker, ∑ j : C.Marker, acceleratedPair _ _ (P i j)

theorem accelerated_norm (hd : 2 ≤ d) (P : Plans C) (H : Plans.Valid C P) :
    acceleratedNorm C P = BooleanVerification.Vector.norm C.outputCoeff := by
  rw [← C.schoolbook_correct hd]
  unfold acceleratedNorm ExactNorm.Circuit.schoolbook
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [accelerated_pair _ _ _ (H i j),ExactNorm.pair_correct]

def guardedAccelerated (L : ℕ) (P : Plans C) : Option ℤ :=
  if C.guards L then some (acceleratedNorm C P) else none

theorem guarded_agree (hd : 2 ≤ d) (L : ℕ) (P : Plans C) (H : Plans.Valid C P) :
    guardedAccelerated C L P = C.guardedNorm L := by
  unfold guardedAccelerated ExactNorm.Circuit.guardedNorm
  rw [accelerated_norm C hd P H, C.stored_eq, C.schoolbook_correct hd]

theorem guarded_accelerated_exact (hd : 2 ≤ d) (L : ℕ) (P : Plans C) (H : Plans.Valid C P)
    (z : ℤ) (hz : guardedAccelerated C L P = some z) :
    z = BooleanVerification.Vector.norm C.outputCoeff :=
  C.guarded_exact hd L z (guarded_agree C hd L P H ▸ hz)

end Norm
end Rectangular
