import ExactNorm

set_option warningAsError true
open scoped BigOperators

namespace Rectangular

abbrev Mat (R I J : Type) := I × J → R

scoped instance productEnumeration {I J : Type} [Fintype I] [Fintype J] : Fintype (I × J) where
  elems := Finset.univ ×ˢ Finset.univ
  complete := by intro x; simp

theorem sum_product_finset {R I J : Type} [AddCommMonoid R] (a : Finset I) (b : Finset J)
    (f : I × J → R) :
    (∑ x ∈ a ×ˢ b, f x) = ∑ i ∈ a, ∑ j ∈ b, f (i,j) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    have h : Disjoint ({i} : Finset I) a := by simp [hi]
    have he : insert i a = ({i} : Finset I).disjUnion a h := by ext j; simp
    rw [he, Finset.disjUnion_product, Finset.sum_disjUnion, Finset.sum_disjUnion, ih,
      Finset.sum_singleton, Finset.singleton_product, Finset.sum_map]
    rfl

theorem sum_product {R I J : Type} [AddCommMonoid R] [Fintype I] [Fintype J]
    (f : I × J → R) : (∑ x, f x) = ∑ i, ∑ j, f (i,j) :=
  sum_product_finset _ _ f

theorem sum_swap {R I J : Type} [AddCommMonoid R] [Fintype I] [Fintype J]
    (f : I → J → R) : (∑ i, ∑ j, f i j) = ∑ j, ∑ i, f i j := by
  classical
  have aux (s : Finset I) : (∑ i ∈ s, ∑ j, f i j) = ∑ j, ∑ i ∈ s, f i j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_insert hi]
  exact aux Finset.univ

def mm {R I J K : Type} [Semiring R] [Fintype J] (X : Mat R I J) (Y : Mat R J K) :
    Mat R I K :=
  fun p => ∑ j, X (p.1,j) * Y (j,p.2)

def trans {R I J : Type} (X : Mat R I J) : Mat R J I :=
  fun p => X (p.2,p.1)

theorem trans_mm {R I J K : Type} [CommSemiring R] [Fintype J]
    (X : Mat R I J) (Y : Mat R J K) :
    trans (mm X Y) = mm (trans Y) (trans X) := by
  funext p
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

structure Witness (R I J K T : Type) where
  left : T → Mat R I J
  right : T → Mat R J K
  out : T → Mat R I K

namespace Witness
variable {R I J K T : Type} [CommSemiring R] [Fintype T]

def coefficient (W : Witness R I J K T) (p : I × J) (q : J × K) (ij : I × K) : R :=
  ∑ t, W.out t ij * (W.left t p * W.right t q)

def Valid [DecidableEq I] [DecidableEq J] [DecidableEq K] (W : Witness R I J K T) : Prop :=
  ∀ (p : I × J) (q : J × K) (ij : I × K),
    W.coefficient p q ij = if p.1 = ij.1 ∧ q.2 = ij.2 ∧ p.2 = q.1 then 1 else 0

def check [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
    [DecidableEq K] [DecidableEq R] (W : Witness R I J K T) : Bool := by
  exact decide (∀ (p : I × J) (q : J × K) (ij : I × K),
    W.coefficient p q ij = if p.1 = ij.1 ∧ q.2 = ij.2 ∧ p.2 = q.1 then 1 else 0)

theorem check_iff [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
    [DecidableEq K] [DecidableEq R] (W : Witness R I J K T) :
    W.check = true ↔ W.Valid := by
  simp [check,Valid]

def linear {P : Type} [Fintype P] (w x : P → R) : R := ∑ i, w i * x i

def run [Fintype I] [Fintype J] [Fintype K] (W : Witness R I J K T)
    (X : Mat R I J) (Y : Mat R J K) : Mat R I K :=
  fun ij => ∑ t, W.out t ij * (linear (W.left t) X * linear (W.right t) Y)

theorem expand [Fintype I] [Fintype J] [Fintype K] (W : Witness R I J K T)
    (X : Mat R I J) (Y : Mat R J K) (ij : I × K) :
    W.run X Y ij = ∑ p, ∑ q, W.coefficient p q ij * (X p * Y q) := by
  unfold run linear coefficient
  simp only [Finset.sum_mul, Finset.mul_sum]
  let f (t : T) (p : I × J) (q : J × K) := W.out t ij * (W.left t p * X p * (W.right t q * Y q))
  calc
    _ = ∑ t, ∑ p, ∑ q, f t p q :=
      Finset.sum_congr rfl fun _ _ => sum_swap _
    _ = ∑ p, ∑ t, ∑ q, f t p q := sum_swap _
    _ = ∑ p, ∑ q, ∑ t, f t p q := Finset.sum_congr rfl fun _ _ => sum_swap _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro t _
      dsimp [f]
      ring

theorem correct [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] (W : Witness R I J K T)
    (h : W.Valid) (X : Mat R I J) (Y : Mat R J K) : W.run X Y = mm X Y := by
  unfold Valid at h
  funext ij
  rw [W.expand]
  simp only [h, sum_product]
  have inner (i : I) (k : J) : (∑ l : J, ∑ j : K,
      (if i = ij.1 ∧ j = ij.2 ∧ k = l then (1 : R) else 0) * (X (i,k) * Y (l,j))) =
        if i = ij.1 then X (i,k) * Y (k,ij.2) else 0 := by
    by_cases hi : i = ij.1
    · simp only [hi, true_and, if_true]
      have step (l : J) : (∑ j : K,
          (if j = ij.2 ∧ k = l then (1 : R) else 0) * (X (ij.1,k) * Y (l,j))) =
            if l = k then X (ij.1,k)*Y (k,ij.2) else 0 := by
        by_cases hl : l = k
        · subst l
          simp
        · simp [Ne.symm hl,hl]
      simp only [step, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · simp [hi]
  simp only [inner, mm]
  have outer (i : I) : (∑ k : J, if i = ij.1 then X (i,k) * Y (k,ij.2) else 0) =
      if i = ij.1 then ∑ k : J, X (ij.1,k) * Y (k,ij.2) else 0 := by
    by_cases hi : i = ij.1 <;> simp [hi]
  rw [show (∑ i : I, ∑ k : J, if i = ij.1 then X (i,k)*Y (k,ij.2) else 0) =
    ∑ i : I, if i = ij.1 then ∑ k : J, X (ij.1,k)*Y (k,ij.2) else 0 from
      Finset.sum_congr rfl fun i _ => outer i]
  simp

def rotate (W : Witness R I J K T) : Witness R J K I T :=
  ⟨W.right, fun t p => W.out t (p.2,p.1), fun t p => W.left t (p.2,p.1)⟩

theorem rotate_valid [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {W : Witness R I J K T} (h : W.Valid) : W.rotate.Valid := by
  rintro ⟨j,k⟩ ⟨k',i⟩ ⟨j',i'⟩
  have hh := h (i',j') (j,k) (i,k')
  have he : W.rotate.coefficient (j,k) (k',i) (j',i') = W.coefficient (i',j') (j,k) (i,k') := by
    unfold coefficient
    apply Finset.sum_congr rfl
    intro t _
    simp only [rotate]
    ring
  rw [he,hh]
  simp only [Prod.fst,Prod.snd]
  have hr : (i' = i ∧ k = k' ∧ j' = j) ↔ (j = j' ∧ i = i' ∧ k = k') := by
    exact ⟨fun ⟨a,b,c⟩ => ⟨c.symm,a.symm,b⟩, fun ⟨a,b,c⟩ => ⟨b.symm,c,a.symm⟩⟩
  split
  next hp => rw [if_pos (hr.mp hp)]
  next hp => rw [if_neg (fun hn => hp (hr.mpr hn))]

def transpose (W : Witness R I J K T) : Witness R K J I T :=
  ⟨fun t => trans (W.right t), fun t => trans (W.left t), fun t => trans (W.out t)⟩

theorem transpose_valid [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {W : Witness R I J K T} (h : W.Valid) : W.transpose.Valid := by
  rintro ⟨k,j⟩ ⟨j',i⟩ ⟨k',i'⟩
  have hh := h (i,j') (j,k) (i',k')
  have he : W.transpose.coefficient (k,j) (j',i) (k',i') =
      W.coefficient (i,j') (j,k) (i',k') := by
    unfold coefficient
    apply Finset.sum_congr rfl
    intro t _
    simp only [transpose,trans]
    ring
  rw [he,hh]
  simp only [Prod.fst,Prod.snd]
  have hr : (i = i' ∧ k = k' ∧ j' = j) ↔ (k = k' ∧ i = i' ∧ j = j') := by
    exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩, fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩⟩
  split
  next hp => rw [if_pos (hr.mp hp)]
  next hp => rw [if_neg (fun hn => hp (hr.mpr hn))]

end Witness
end Rectangular
