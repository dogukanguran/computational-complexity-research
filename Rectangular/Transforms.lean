import Rectangular.Bilinear

set_option warningAsError true
open scoped BigOperators Rectangular

namespace Rectangular
namespace Witness

variable {R I J K T I' J' K' T' : Type} [CommSemiring R] [Fintype T] [Fintype T']

def tensor (W : Witness R I J K T) (V : Witness R I' J' K' T') :
    Witness R (I × I') (J × J') (K × K') (T × T') where
  left t p := W.left t.1 (p.1.1,p.2.1)*V.left t.2 (p.1.2,p.2.2)
  right t p := W.right t.1 (p.1.1,p.2.1)*V.right t.2 (p.1.2,p.2.2)
  out t p := W.out t.1 (p.1.1,p.2.1)*V.out t.2 (p.1.2,p.2.2)

theorem tensor_coefficient (W : Witness R I J K T) (V : Witness R I' J' K' T')
    (p : (I × I') × (J × J')) (q : (J × J') × (K × K')) (z : (I × I') × (K × K')) :
    (W.tensor V).coefficient p q z =
      W.coefficient (p.1.1,p.2.1) (q.1.1,q.2.1) (z.1.1,z.2.1) *
      V.coefficient (p.1.2,p.2.2) (q.1.2,q.2.2) (z.1.2,z.2.2) := by
  unfold coefficient
  rw [sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [tensor]
  ring

theorem tensor_valid [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [DecidableEq I'] [DecidableEq J'] [DecidableEq K']
    {W : Witness R I J K T} {V : Witness R I' J' K' T'}
    (hW : W.Valid) (hV : V.Valid) : (W.tensor V).Valid := by
  intro p q z
  rw [tensor_coefficient,hW,hV]
  simp only [Prod.fst,Prod.snd]
  by_cases hm : p.1 = z.1 ∧ q.2 = z.2 ∧ p.2 = q.1
  · obtain ⟨a,b,c⟩ := hm
    simp [a,b,c]
  · by_cases h1 : p.1.1 = z.1.1 ∧ q.2.1 = z.2.1 ∧ p.2.1 = q.1.1
    · by_cases h2 : p.1.2 = z.1.2 ∧ q.2.2 = z.2.2 ∧ p.2.2 = q.1.2
      · exact (hm ⟨Prod.ext h1.1 h2.1,Prod.ext h1.2.1 h2.2.1,Prod.ext h1.2.2 h2.2.2⟩).elim
      · simp [h1,h2,hm]
    · simp [h1,hm]

theorem tensor_terms : Fintype.card (T × T') = Fintype.card T * Fintype.card T' :=
  Finset.card_product _ _

def restrict (W : Witness R I' J' K' T) (ei : I ↪ I') (ej : J ↪ J') (ek : K ↪ K') :
    Witness R I J K T :=
  ⟨fun t p => W.left t (ei p.1,ej p.2),fun t p => W.right t (ej p.1,ek p.2),
    fun t p => W.out t (ei p.1,ek p.2)⟩

theorem restrict_valid [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [DecidableEq I'] [DecidableEq J'] [DecidableEq K']
    {W : Witness R I' J' K' T} (hW : W.Valid)
    (ei : I ↪ I') (ej : J ↪ J') (ek : K ↪ K') : (W.restrict ei ej ek).Valid := by
  intro p q z
  change W.coefficient (ei p.1,ej p.2) (ej q.1,ek q.2) (ei z.1,ek z.2) = _
  rw [hW]
  simp [ei.injective.eq_iff,ej.injective.eq_iff,ek.injective.eq_iff]

end Witness

section Padding
variable {R I J I' J' : Type} [Semiring R] [Fintype I] [Fintype J]
  [DecidableEq I'] [DecidableEq J']

def pad (ei : I ↪ I') (ej : J ↪ J') (X : Mat R I J) : Mat R I' J' :=
  fun p => ∑ i, ∑ j, if ei i = p.1 ∧ ej j = p.2 then X (i,j) else 0

def crop (ei : I ↪ I') (ej : J ↪ J') (X : Mat R I' J') : Mat R I J :=
  fun p => X (ei p.1,ej p.2)

theorem pad_at (ei : I ↪ I') (ej : J ↪ J') (X : Mat R I J) (i : I) (j : J) :
    pad ei ej X (ei i,ej j) = X (i,j) := by
  classical
  unfold pad
  simp only [Prod.fst, Prod.snd, ei.injective.eq_iff, ej.injective.eq_iff]
  have step (a : I) : (∑ b : J, if a=i ∧ b=j then X (a,b) else 0) =
      if a=i then X (a,j) else 0 := by by_cases ha : a=i <;> simp [ha]
  simp [step]

theorem pad_outside_column (ei : I ↪ I') (ej : J ↪ J') (X : Mat R I J)
    (i : I') (j : J') (h : ∀ b, ej b ≠ j) : pad ei ej X (i,j) = 0 := by
  simp [pad,h]

end Padding

theorem crop_mm_pad {R I J K I' J' K' : Type} [Semiring R]
    [Fintype I] [Fintype J] [Fintype K] [Fintype J']
    [DecidableEq I'] [DecidableEq J'] [DecidableEq K']
    (ei : I ↪ I') (ej : J ↪ J') (ek : K ↪ K') (X : Mat R I J) (Y : Mat R J K) :
    crop ei ek (mm (pad ei ej X) (pad ej ek Y)) = mm X Y := by
  funext ⟨i,k⟩
  let f (y : J') := pad ei ej X (ei i,y)*pad ej ek Y (y,ek k)
  change (∑ y, f y) = ∑ j, X (i,j)*Y (j,k)
  calc
    _ = ∑ y ∈ Finset.univ.map ej, f y := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      have hz (b : J) : ej b ≠ y := fun h => hy (Finset.mem_map.mpr ⟨b,Finset.mem_univ _,h⟩)
      dsimp [f]
      rw [pad_outside_column ei ej X _ _ hz,zero_mul]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      simp [f,pad_at]

structure Plan (R I J K : Type) where
  rows : ℕ
  inner : ℕ
  cols : ℕ
  terms : ℕ
  row : I ↪ Fin rows
  along : J ↪ Fin inner
  col : K ↪ Fin cols
  witness : Witness R (Fin rows) (Fin inner) (Fin cols) (Fin terms)

def Plan.Valid {R I J K : Type} [CommSemiring R] (P : Plan R I J K) : Prop := P.witness.Valid

def Plan.run {R I J K : Type} [CommSemiring R] [Fintype I] [Fintype J] [Fintype K]
    (P : Plan R I J K) (X : Mat R I J) (Y : Mat R J K) : Mat R I K :=
  crop P.row P.col (P.witness.run (pad P.row P.along X) (pad P.along P.col Y))

theorem Plan.correct {R I J K : Type} [CommSemiring R] [Fintype I] [Fintype J] [Fintype K]
    (P : Plan R I J K) (h : P.Valid) (X : Mat R I J) (Y : Mat R J K) :
    P.run X Y = mm X Y := by
  unfold Plan.run
  rw [P.witness.correct h, crop_mm_pad]

end Rectangular
