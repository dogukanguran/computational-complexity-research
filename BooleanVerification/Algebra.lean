import BooleanVerification.Vectors
import Mathlib.Data.Fintype.Pi

set_option warningAsError true
open scoped BigOperators

namespace BooleanVerification

/-- Keep coefficient coordinates satisfying the chosen type filter. -/
def project {ι : Type} (keep : ι → Bool) (f : Vector ι) : Vector ι :=
  fun i => if keep i then f i else 0

theorem project_add {ι : Type} (keep : ι → Bool) (f g : Vector ι) :
    project keep (f + g) = project keep f + project keep g := by
  funext i
  cases hi : keep i <;> simp [project, hi]

/-- Retain coefficient coordinates with the prescribed zero-one group degrees. -/
def projectType {M G : Type} [Fintype G] (degree : M → G → ℕ) (target : G → Bool)
    (f : Vector M) : Vector M :=
  project (fun m => decide (∀ j, degree m j = if target j then 1 else 0)) f

theorem projectType_add {M G : Type} [Fintype G] (degree : M → G → ℕ) (target : G → Bool)
    (f g : Vector M) :
    projectType degree target (f + g) = projectType degree target f + projectType degree target g :=
  project_add _ f g

theorem full_type_coefficient {M G : Type} [Fintype G] (degree : M → G → ℕ)
    (f : Vector M) (m : M) :
    projectType degree (fun _ => true) f m = if ∀ j, degree m j = 1 then f m else 0 := by
  simp [projectType, project]

/-- Separated input coordinates give a unique pair for every output coordinate. -/
theorem project_separated_product {ι κ : Type} (left : ι → Bool) (right : κ → Bool)
    (f : Vector ι) (g : Vector κ) :
    project (fun x : ι × κ => left x.1 && right x.2) (fun x => f x.1 * g x.2) =
      fun x => project left f x.1 * project right g x.2 := by
  funext x
  cases hl : left x.1 <;> cases hr : right x.2 <;> simp [project, hl, hr]

/-- Nonnegative group degrees of a squarefree output split into disjoint types. -/
theorem group_degree_split {ι : Type} (a b : ι → ℕ) (target : ι → Bool)
    (h : ∀ i, a i + b i = if target i then 1 else 0) :
    ∀ i, if target i then (a i = 1 ∧ b i = 0) ∨ (a i = 0 ∧ b i = 1)
      else a i = 0 ∧ b i = 0 := by
  intro i
  have hi := h i
  cases hbit : target i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> omega

private theorem swap_sums {A B : Type} (s : Finset A) (t : Finset B) (f : A → B → ℤ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_insert ha]

private theorem swap_univ {A B : Type} [Fintype A] [Fintype B] {f : A → B → ℤ} :
    (∑ a, ∑ b, f a b) = ∑ b, ∑ a, f a b :=
  swap_sums _ _ f

section Contraction
variable {A B D R : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype R]

theorem contract_middle (f : A → B → ℤ) (g : D → R → ℤ)
    (u : A → D → ℤ) (v : B → R → ℤ) :
    (∑ i, ∑ l, ∑ j, ∑ k, f i j * g k l * u i k * v j l) =
      ∑ i, ∑ l, (∑ j, f i j * v j l) * (∑ k, u i k * g k l) := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem contract_outer (f : A → B → ℤ) (g : D → R → ℤ)
    (u : A → D → ℤ) (v : B → R → ℤ) :
    (∑ j, ∑ k, ∑ i, ∑ l, f i j * g k l * u i k * v j l) =
      ∑ j, ∑ k, (∑ i, f i j * u i k) * (∑ l, g k l * v j l) := by
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem same_contraction_sum (f : A → B → ℤ) (g : D → R → ℤ)
    (u : A → D → ℤ) (v : B → R → ℤ) :
    (∑ i, ∑ l, ∑ j, ∑ k, f i j * g k l * u i k * v j l) =
      ∑ j, ∑ k, ∑ i, ∑ l, f i j * g k l * u i k * v j l := by
  let H (i : A) (j : B) (k : D) (l : R) := f i j * g k l * u i k * v j l
  change (∑ i, ∑ l, ∑ j, ∑ k, H i j k l) = ∑ j, ∑ k, ∑ i, ∑ l, H i j k l
  calc
    _ = ∑ i, ∑ j, ∑ l, ∑ k, H i j k l :=
      Finset.sum_congr rfl (fun _ _ => swap_univ)
    _ = ∑ j, ∑ i, ∑ l, ∑ k, H i j k l := swap_univ
    _ = ∑ j, ∑ i, ∑ k, ∑ l, H i j k l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => swap_univ))
    _ = _ := Finset.sum_congr rfl (fun _ _ => swap_univ)

end Contraction

theorem balanced_opposite (a b c e k d : ℕ)
    (h : 6 * (k - 1) < d)
    (hab : d ≤ 3 * (a + b)) (hac : d ≤ 3 * (a + c))
    (hbe : d ≤ 3 * (b + e)) (hce : d ≤ 3 * (c + e)) :
    (k ≤ a ∧ k ≤ e) ∨ (k ≤ b ∧ k ≤ c) := by
  by_contra bad
  push_neg at bad
  have h₁ := bad.1
  have h₂ := bad.2
  omega

theorem balanced_opposite_ceil (a b c e d : ℕ) (hd : 2 ≤ d)
    (hab : d ≤ 3 * (a + b)) (hac : d ≤ 3 * (a + c))
    (hbe : d ≤ 3 * (b + e)) (hce : d ≤ 3 * (c + e)) :
    let k := (d + 5) / 6
    (k ≤ a ∧ k ≤ e) ∨ (k ≤ b ∧ k ≤ c) :=
  balanced_opposite a b c e _ d (by omega) hab hac hbe hce

/-- Bilinearity identifies exact signed accumulation with the coefficient inner product. -/
theorem ordered_pair_accumulation {ι S T : Type} [Fintype ι] [Fintype S] [Fintype T]
    (f : S → Vector ι) (g : T → Vector ι) :
    Vector.dot (fun x => ∑ i, f i x) (fun x => ∑ j, g j x) =
      ∑ i, ∑ j, Vector.dot (f i) (g j) := by
  unfold Vector.dot Task008.dot
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ x, ∑ i, ∑ j, f i x * g j x :=
      Finset.sum_congr rfl (fun _ _ => swap_univ)
    _ = ∑ i, ∑ x, ∑ j, f i x * g j x := swap_univ
    _ = _ := Finset.sum_congr rfl (fun _ _ => swap_univ)

end BooleanVerification
