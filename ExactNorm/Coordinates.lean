import ExactNorm.Factors

set_option warningAsError true
open scoped BigOperators

namespace ExactNorm

structure Split {d : ℕ} (S A B : Shape d) : Prop where
  left : A ⊆ S
  right : B ⊆ S
  cover : ∀ j ∈ S, j ∈ A ∨ j ∈ B
  disjoint : Disjoint A B

namespace Split
variable {d : ℕ} {w : Width d} {S A B : Shape d}

def join (p : Split S A B) (a : Coord w A) (b : Coord w B) : Coord w S :=
  fun j => if h : j.val ∈ A then a ⟨j.val, h⟩ else
    b ⟨j.val, (p.cover j.val j.property).resolve_left h⟩

theorem join_left (p : Split S A B) (a : Coord w A) (b : Coord w B) (j : Group d)
    (hj : j ∈ A) : p.join a b ⟨j, p.left hj⟩ = a ⟨j, hj⟩ := by
  simp [join, hj]

theorem join_right (p : Split S A B) (a : Coord w A) (b : Coord w B) (j : Group d)
    (hj : j ∈ B) : p.join a b ⟨j, p.right hj⟩ = b ⟨j, hj⟩ := by
  have hA : j ∉ A := fun ha => Finset.disjoint_left.mp p.disjoint ha hj
  simp [join, hA]

def equiv (p : Split S A B) : Coord w S ≃ (Coord w A × Coord w B) where
  toFun x := (restrict p.left x, restrict p.right x)
  invFun z := p.join z.1 z.2
  left_inv x := by
    funext ⟨j, h⟩
    by_cases hA : j ∈ A <;> simp [join, restrict, hA]
  right_inv z := by
    apply Prod.ext
    · funext ⟨j, h⟩
      exact p.join_left z.1 z.2 j h
    · funext ⟨j, h⟩
      exact p.join_right z.1 z.2 j h

private theorem sum_product_sets {α β : Type} (a : Finset α) (b : Finset β)
    (f : α × β → ℤ) :
    (∑ x ∈ a ×ˢ b, f x) = ∑ x ∈ a, ∑ y ∈ b, f (x,y) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert x a hx ih =>
    have h : Disjoint ({x} : Finset α) a := by simp [hx]
    have he : insert x a = ({x} : Finset α).disjUnion a h := by
      ext y
      simp
    rw [he, Finset.disjUnion_product, Finset.sum_disjUnion, Finset.sum_disjUnion, ih]
    rw [Finset.sum_singleton, Finset.singleton_product, Finset.sum_map]
    rfl

local instance {α β : Type} [Fintype α] [Fintype β] : Fintype (α × β) where
  elems := Finset.univ ×ˢ Finset.univ
  complete := by intro p; simp

theorem sum_join (p : Split S A B) (f : Coord w S → ℤ) :
    (∑ x, f x) = ∑ a, ∑ b, f (p.join a b) := by
  calc
    _ = ∑ z : Coord w A × Coord w B, f (p.join z.1 z.2) := by
      apply Fintype.sum_equiv (p.equiv (w := w))
      intro x
      exact congrArg f ((p.equiv (w := w)).left_inv x).symm
    _ = _ := sum_product_sets _ _ _

theorem card_join (p : Split S A B) :
    Fintype.card (Coord w S) = Fintype.card (Coord w A) * Fintype.card (Coord w B) := by
  rw [Fintype.card_congr (p.equiv (w := w))]
  exact Finset.card_product _ _

end Split

theorem sum_swap {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℤ) :
    (∑ x, ∑ y, f x y) = ∑ y, ∑ x, f x y := by
  classical
  have aux (s : Finset α) :
      (∑ x ∈ s, ∑ y, f x y) = ∑ y, ∑ x ∈ s, f x y := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_insert ha]
  exact aux Finset.univ

end ExactNorm
