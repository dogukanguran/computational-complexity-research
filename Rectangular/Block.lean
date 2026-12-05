import Rectangular.Transforms

set_option warningAsError true
open scoped BigOperators Rectangular

namespace Rectangular

private def rowFrom (v : ℕ → List ℤ) (t : Fin 7) (p : Fin 2 × Fin 2) : ℤ :=
  (v t.val)[2*p.1.val+p.2.val]?.getD 0

def strassen : Witness ℤ (Fin 2) (Fin 2) (Fin 2) (Fin 7) where
  left := rowFrom fun t => match t with
    | 0 => [1,0,0,1]
    | 1 => [0,0,1,1]
    | 2 => [1,0,0,0]
    | 3 => [0,0,0,1]
    | 4 => [1,1,0,0]
    | 5 => [-1,0,1,0]
    | _ => [0,1,0,-1]
  right := rowFrom fun t => match t with
    | 0 => [1,0,0,1]
    | 1 => [1,0,0,0]
    | 2 => [0,1,0,-1]
    | 3 => [-1,0,1,0]
    | 4 => [0,0,0,1]
    | 5 => [1,1,0,0]
    | _ => [0,0,1,1]
  out := rowFrom fun t => match t with
    | 0 => [1,0,0,1]
    | 1 => [0,0,1,-1]
    | 2 => [0,1,0,1]
    | 3 => [1,0,1,0]
    | 4 => [-1,1,0,0]
    | 5 => [0,0,0,1]
    | _ => [1,0,0,0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem strassen_valid : strassen.Valid := by
  unfold Witness.Valid
  decide

theorem strassen_correct (X Y : Mat ℤ (Fin 2) (Fin 2)) :
    strassen.run X Y = mm X Y :=
  strassen.correct strassen_valid X Y

section Block
variable {R I J K T A B C : Type} [CommSemiring R]
  [Fintype I] [Fintype J] [Fintype K] [Fintype T] [Fintype B]

/-- At an outer rank term call the inner product routine once on encoded blocks. -/
def blockLayer (W : Witness R I J K T)
    (child : Mat R A B → Mat R B C → Mat R A C)
    (X : Mat R (I × A) (J × B)) (Y : Mat R (J × B) (K × C)) : Mat R (I × A) (K × C) :=
  fun o => ∑ t, W.out t (o.1.1,o.2.1) *
    child
      (fun p => Witness.linear (W.left t) (fun ij => X ((ij.1,p.1),(ij.2,p.2))))
      (fun p => Witness.linear (W.right t) (fun jk => Y ((jk.1,p.1),(jk.2,p.2))))
      (o.1.2,o.2.2)

theorem block_scaled (W : Witness R I J K T) (Δ : R)
    (hW : ∀ X Y p, W.run X Y p = Δ * mm X Y p)
    (child : Mat R A B → Mat R B C → Mat R A C)
    (hc : ∀ X Y, child X Y = mm X Y)
    (X : Mat R (I × A) (J × B)) (Y : Mat R (J × B) (K × C)) :
    blockLayer W child X Y = fun p => Δ * mm X Y p := by
  funext o
  let F (j : B) : Mat R I J := fun ij => X ((ij.1,o.1.2),(ij.2,j))
  let G (j : B) : Mat R J K := fun jk => Y ((jk.1,j),(jk.2,o.2.2))
  unfold blockLayer
  conv_lhs => simp only [hc, mm, Finset.mul_sum]
  change (∑ t, ∑ j, W.out t (o.1.1,o.2.1) *
    (Witness.linear (W.left t) (F j)*Witness.linear (W.right t) (G j))) =
    Δ * mm X Y o
  rw [sum_swap]
  have h (j : B) := hW (F j) (G j) (o.1.1,o.2.1)
  calc
    _ = ∑ j, Δ * mm (F j) (G j) (o.1.1,o.2.1) := Finset.sum_congr rfl fun j _ => h j
    _ = Δ * (∑ j, mm (F j) (G j) (o.1.1,o.2.1)) := (Finset.mul_sum ..).symm
    _ = _ := by
      congr 1
      unfold mm
      rw [sum_product]
      exact sum_swap _

theorem block_correct [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (W : Witness R I J K T) (hW : W.Valid)
    (child : Mat R A B → Mat R B C → Mat R A C)
    (hc : ∀ X Y, child X Y = mm X Y)
    (X : Mat R (I × A) (J × B)) (Y : Mat R (J × B) (K × C)) :
    blockLayer W child X Y = mm X Y := by
  simpa using block_scaled W 1 (fun x y p => by rw [W.correct hW,one_mul]) child hc X Y

end Block
end Rectangular
