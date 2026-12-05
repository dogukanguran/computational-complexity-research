import Rectangular.Arithmetic

set_option warningAsError true
open scoped BigOperators Rectangular

namespace Rectangular

section Layer
variable {I J K T A B C : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype T] [Fintype B]

def clearedBlock (W : Witness ℚ I J K T)
    (child : Mat ℤ A B → Mat ℤ B C → Mat ℤ A C)
    (X : Mat ℤ (I × A) (J × B)) (Y : Mat ℤ (J × B) (K × C)) :
    Mat ℤ (I × A) (K × C) :=
  fun p => blockLayer (clearedWitness W) child X Y p / scale W

theorem cleared_block_exact [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (W : Witness ℚ I J K T) (hW : W.Valid)
    (child : Mat ℤ A B → Mat ℤ B C → Mat ℤ A C)
    (hc : ∀ X Y, child X Y = mm X Y)
    (X : Mat ℤ (I × A) (J × B)) (Y : Mat ℤ (J × B) (K × C))
    (p : (I × A) × (K × C)) :
    clearedBlock W child X Y p = mm X Y p ∧
      blockLayer (clearedWitness W) child X Y p % scale W = 0 := by
  have h := congrFun (block_scaled (clearedWitness W) (scale W) (cleared_scalar W hW) child hc X Y) p
  exact recoverSignedProduct _ _ _ (scale_pos W) h

end Layer

structure Brick where
  rows : ℕ
  inner : ℕ
  cols : ℕ
  terms : ℕ
  witness : Witness ℚ (Fin rows) (Fin inner) (Fin cols) (Fin terms)

def Axis (size : Brick → ℕ) : List Brick → Type
  | [] => Fin 1
  | b :: rest => Fin (size b) × Axis size rest

instance axisEnumeration (size : Brick → ℕ) (bs : List Brick) : Fintype (Axis size bs) := by
  induction bs with
  | nil => change Fintype (Fin 1); infer_instance
  | cons b bs ih =>
    change Fintype (Fin (size b) × Axis size bs)
    letI := ih
    infer_instance

abbrev Rows := Axis Brick.rows
abbrev Along := Axis Brick.inner
abbrev Columns := Axis Brick.cols

def runStack : (bs : List Brick) → Mat ℤ (Rows bs) (Along bs) →
    Mat ℤ (Along bs) (Columns bs) → Mat ℤ (Rows bs) (Columns bs)
  | [], X,Y => fun p => X (p.1,(0 : Fin 1))*Y ((0 : Fin 1),p.2)
  | b::bs, X,Y => clearedBlock b.witness (runStack bs) X Y

theorem runStack_correct (bs : List Brick) (H : ∀ b ∈ bs, b.witness.Valid)
    (X : Mat ℤ (Rows bs) (Along bs)) (Y : Mat ℤ (Along bs) (Columns bs)) :
    runStack bs X Y = mm X Y := by
  induction bs with
  | nil =>
    funext p
    change X (p.1,(0 : Fin 1))*Y ((0 : Fin 1),p.2) =
      ∑ j : Fin 1, X (p.1,j)*Y (j,p.2)
    have h : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp [Subsingleton.elim i 0]
    rw [h, Finset.sum_singleton]
  | cons b bs ih =>
    funext p
    exact (cleared_block_exact b.witness (H b (List.mem_cons_self ..)) (runStack bs)
      (ih fun b hb => H b (List.mem_cons_of_mem _ hb)) X Y p).1

def leafCalls : List Brick → ℕ
  | [] => 1
  | b::bs => b.terms * leafCalls bs

theorem leafCalls_product (bs : List Brick) : leafCalls bs = (bs.map Brick.terms).prod := by
  induction bs <;> simp [leafCalls, *]

end Rectangular
