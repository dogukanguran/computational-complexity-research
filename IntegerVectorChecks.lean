import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option warningAsError true

open scoped BigOperators

namespace Task008

variable {ι : Type} [Fintype ι]

def mass (w : ι → ℤ) : ℤ := ∑ i, w i
def dot (u v : ι → ℤ) : ℤ := ∑ i, u i * v i
def IsBoolean (w : ι → ℤ) : Prop := ∀ i, w i = 0 ∨ w i = 1

private theorem vanishes (f : ι → ℤ) (hn : ∀ i, 0 ≤ f i)
    (hz : (∑ i, f i) = 0) (i : ι) : f i = 0 := by
  classical
  have aux (s : Finset ι) : (0 ≤ ∑ j ∈ s, f j) ∧
      ((∑ j ∈ s, f j) = 0 → ∀ j ∈ s, f j = 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine ⟨add_nonneg (hn a) ih.1, ?_⟩
      intro h j hj
      have h0 : f a = 0 := by linarith [hn a, ih.1]
      have h1 : (∑ j ∈ s, f j) = 0 := by linarith
      rcases Finset.mem_insert.mp hj with rfl | hm
      · exact h0
      · exact ih.2 h1 j hm
  exact (aux Finset.univ).2 hz i (Finset.mem_univ i)

theorem booleanity (w : ι → ℤ) : dot w w = mass w ↔ IsBoolean w := by
  constructor
  · intro h i
    have hz : (∑ j, (w j * w j - w j)) = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h
    have hnonneg (j : ι) : 0 ≤ w j * w j - w j := by
      by_cases hle : w j ≤ 0
      · exact sub_nonneg.mpr (hle.trans (mul_self_nonneg _))
      · have h1 : 1 ≤ w j := by omega
        have hp := mul_nonneg (show 0 ≤ w j by omega) (show 0 ≤ w j - 1 by omega)
        linarith only [hp]
    have hi := vanishes (fun j => w j * w j - w j) hnonneg hz i
    have hp : w i * (w i - 1) = 0 := by linarith only [hi]
    rcases mul_eq_zero.mp hp with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · intro h
    apply Finset.sum_congr rfl
    intro i _
    rcases h i with hi | hi <;> simp [hi]

private theorem support_of_dot {u w : ι → ℤ} (hu : IsBoolean u) (hw : IsBoolean w)
    (h : dot w u = mass w) (i : ι) : w i ≤ u i := by
  have hz : (∑ j, (w j - w j * u j)) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h.symm
  have hi := vanishes (fun j => w j - w j * u j) (fun j => by
    rcases hu j with p | p <;> rcases hw j with q | q <;> norm_num [p, q]) hz i
  rcases hu i with p | p <;> rcases hw i with q | q <;> norm_num [p, q] at hi ⊢

theorem and_consistency (u v w : ι → ℤ) (hu : IsBoolean u) (hv : IsBoolean v) :
    (dot w w = mass w ∧ dot w u = mass w ∧ dot w v = mass w ∧ mass w = dot u v)
      ↔ ∀ i, w i = u i * v i := by
  constructor
  · rintro ⟨hb, hwu, hwv, ht⟩ i
    have hw := (booleanity w).mp hb
    have hz : (∑ j, (u j * v j - w j)) = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ht.symm
    have hi := vanishes (fun j => u j * v j - w j) (fun j => by
      have h1 := support_of_dot hu hw hwu j
      have h2 := support_of_dot hv hw hwv j
      rcases hu j with p | p <;> rcases hv j with q | q <;> rcases hw j with r | r <;>
        norm_num [p, q, r] at *) hz i
    exact (sub_eq_zero.mp hi).symm
  · intro h
    have hb : IsBoolean w := by
      intro i
      rcases hu i with p | p <;> rcases hv i with q | q <;> simp [h i, p, q]
    refine ⟨(booleanity w).mpr hb, ?_, ?_, ?_⟩
    all_goals
      apply Finset.sum_congr rfl
      intro i _
      rcases hu i with p | p <;> rcases hv i with q | q <;> simp [h i, p, q]

theorem or_consistency (u v w : ι → ℤ) (hu : IsBoolean u) (hv : IsBoolean v) :
    (dot w w = mass w ∧ dot w u = mass u ∧ dot w v = mass v ∧
      mass w = mass u + mass v - dot u v) ↔ ∀ i, w i = u i + v i - u i * v i := by
  constructor
  · rintro ⟨hb, hwu, hwv, ht⟩ i
    have hw := (booleanity w).mp hb
    have hu' : dot u w = mass u := by simpa [dot, mul_comm] using hwu
    have hv' : dot v w = mass v := by simpa [dot, mul_comm] using hwv
    have hz : (∑ j, (w j - (u j + v j - u j * v j))) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      exact sub_eq_zero.mpr ht
    have hi := vanishes (fun j => w j - (u j + v j - u j * v j)) (fun j => by
      have h1 := support_of_dot hw hu hu' j
      have h2 := support_of_dot hw hv hv' j
      rcases hu j with p | p <;> rcases hv j with q | q <;> rcases hw j with r | r <;>
        norm_num [p, q, r] at *) hz i
    exact sub_eq_zero.mp hi
  · intro h
    have hb : IsBoolean w := by
      intro i
      rcases hu i with p | p <;> rcases hv i with q | q <;> norm_num [h i, p, q]
    refine ⟨(booleanity w).mpr hb, ?_, ?_, ?_⟩
    · apply Finset.sum_congr rfl
      intro i _
      rcases hu i with p | p <;> rcases hv i with q | q <;> norm_num [h i, p, q]
    · apply Finset.sum_congr rfl
      intro i _
      rcases hu i with p | p <;> rcases hv i with q | q <;> norm_num [h i, p, q]
    · simp only [mass, dot, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => h i)

theorem polarization (u v : ι → ℤ) :
    dot (fun i => u i + v i) (fun i => u i + v i) - dot u u - dot v v
      = 2 * dot u v := by
  unfold dot
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Task008

