import ExactNorm.Coordinates

set_option warningAsError true
open scoped BigOperators

namespace ExactNorm

namespace Regions
variable {d : ℕ}

def a (S T : Shape d) : Shape d := S ∩ T
def b (S T : Shape d) : Shape d := S \ T
def c (S T : Shape d) : Shape d := Sᶜ ∩ T
def e (S T : Shape d) : Shape d := Sᶜ \ T

theorem full (S : Shape d) : Split Finset.univ S Sᶜ := by
  refine ⟨Finset.subset_univ _, Finset.subset_univ _, ?_, ?_⟩
  · intro j _
    exact (em (j ∈ S)).imp_right Finset.mem_compl.mpr
  · exact Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_compl.mp hb) ha

private theorem makeSplit {S A B : Shape d}
    (h : ∀ j, j ∈ S ↔ j ∈ A ∨ j ∈ B) (hd : ∀ j, j ∈ A → j ∉ B) :
    Split S A B :=
  ⟨fun j hj => (h j).mpr (Or.inl hj), fun j hj => (h j).mpr (Or.inr hj),
    fun j hj => (h j).mp hj, Finset.disjoint_left.mpr fun _ hj hk => hd _ hj hk⟩

theorem ab (S T : Shape d) : Split S (a S T) (b S T) := by
  apply makeSplit
  · intro j
    by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [a,b,hs,ht]
  · intro j
    by_cases ht : j ∈ T <;> simp [a,b,ht]

theorem ce (S T : Shape d) : Split Sᶜ (c S T) (e S T) := by
  exact ab Sᶜ T

theorem ac (S T : Shape d) : Split T (a S T) (c S T) := by
  apply makeSplit
  · intro j
    by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [a,c,hs,ht]
  · intro j
    by_cases hs : j ∈ S <;> simp [a,c,hs]

theorem be (S T : Shape d) : Split Tᶜ (b S T) (e S T) := by
  apply makeSplit
  · intro j
    by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [b,e,hs,ht]
  · intro j
    by_cases hs : j ∈ S <;> simp [b,e,hs]

theorem card_split {S A B : Shape d} (h : Split S A B) :
    S.card = A.card + B.card := by
  have e : A ∪ B = S := by
    ext j
    exact Finset.mem_union.trans ⟨fun hh => hh.elim (fun ha => h.left ha) (fun hb => h.right hb), h.cover j⟩
  rw [← e, Finset.card_union_of_disjoint h.disjoint]

theorem eligible (S T : Shape d) (hd : 2 ≤ d) (hs : Circuit.Balanced S)
    (ht : Circuit.Balanced T) :
    let k := (d + 5) / 6
    (k ≤ (a S T).card ∧ k ≤ (e S T).card) ∨
      (k ≤ (b S T).card ∧ k ≤ (c S T).card) := by
  have h1 := card_split (ab S T)
  have h2 := card_split (ac S T)
  have h3 := card_split (be S T)
  have h4 := card_split (ce S T)
  obtain ⟨hS, _, hSc, _⟩ := hs
  obtain ⟨hT, _, hTc, _⟩ := ht
  rw [h1] at hS
  rw [h2] at hT
  rw [h3] at hTc
  rw [h4] at hSc
  exact BooleanVerification.balanced_opposite_ceil _ _ _ _ _ hd hS hT hTc hSc

end Regions

section Pair
variable {d : ℕ} {w : Width d} (p q : Term w)
open Regions

def first (i : Coord w (a p.cut q.cut)) (j : Coord w (b p.cut q.cut)) :=
  p.left ((ab p.cut q.cut).join i j)

def second (k : Coord w (c p.cut q.cut)) (l : Coord w (e p.cut q.cut)) :=
  p.right ((ce p.cut q.cut).join k l)

def third (i : Coord w (a p.cut q.cut)) (k : Coord w (c p.cut q.cut)) :=
  q.left ((ac p.cut q.cut).join i k)

def fourth (j : Coord w (b p.cut q.cut)) (l : Coord w (e p.cut q.cut)) :=
  q.right ((be p.cut q.cut).join j l)

def pack (i : Coord w (a p.cut q.cut)) (j : Coord w (b p.cut q.cut))
    (k : Coord w (c p.cut q.cut)) (l : Coord w (e p.cut q.cut)) : fullCoord w :=
  (full p.cut).join ((ab p.cut q.cut).join i j) ((ce p.cut q.cut).join k l)

theorem pack_restrict (i : Coord w (a p.cut q.cut)) (j : Coord w (b p.cut q.cut))
    (k : Coord w (c p.cut q.cut)) (l : Coord w (e p.cut q.cut)) :
    let x := pack p q i j k l
    restrict (Finset.subset_univ p.cut) x = (ab p.cut q.cut).join i j ∧
    restrict (Finset.subset_univ p.cutᶜ) x = (ce p.cut q.cut).join k l ∧
    restrict (Finset.subset_univ q.cut) x = (ac p.cut q.cut).join i k ∧
    restrict (Finset.subset_univ q.cutᶜ) x = (be p.cut q.cut).join j l := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext ⟨h, hh⟩
    exact (full p.cut).join_left _ _ h hh
  · funext ⟨h, hh⟩
    exact (full p.cut).join_right _ _ h hh
  · funext ⟨h, hh⟩
    have ha : h ∈ a p.cut q.cut ↔ h ∈ p.cut := by simp [a,hh]
    by_cases hp : h ∈ p.cut
    · have hA := ha.mpr hp
      simp [pack, restrict, Split.join, hp, hA]
    · have hC : h ∈ c p.cut q.cut := by simp [c,hp,hh]
      have hnA : h ∉ a p.cut q.cut := fun hA => hp (ha.mp hA)
      simp [pack, restrict, Split.join, hp, hC, hnA]
  · funext ⟨h, hh⟩
    have ht : h ∉ q.cut := Finset.mem_compl.mp hh
    have hb : h ∈ b p.cut q.cut ↔ h ∈ p.cut := by simp [b,ht]
    by_cases hp : h ∈ p.cut
    · have hB := hb.mpr hp
      have hnA : h ∉ a p.cut q.cut := by simp [a,ht]
      simp [pack, restrict, Split.join, hp, hB, hnA]
    · have hnB : h ∉ b p.cut q.cut := fun hB => hp (hb.mp hB)
      have hnC : h ∉ c p.cut q.cut := by simp [c,ht]
      simp [pack, restrict, Split.join, hp, hnB, hnC]

theorem unpacked_inner :
    BooleanVerification.Vector.dot p.value q.value =
      ∑ i, ∑ j, ∑ k, ∑ l, first p q i j * second p q k l * third p q i k * fourth p q j l := by
  let xS := p.cut
  let xT := q.cut
  unfold BooleanVerification.Vector.dot Task008.dot
  change (∑ x : Coord w Finset.univ, p.value x * q.value x) = _
  rw [(full xS).sum_join (fun x => p.value x * q.value x)]
  rw [(ab xS xT).sum_join (fun a => ∑ y, p.value ((full xS).join a y) *
    q.value ((full xS).join a y))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(ce xS xT).sum_join (fun y =>
    p.value ((full xS).join ((ab xS xT).join i j) y) *
    q.value ((full xS).join ((ab xS xT).join i j) y))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change p.value (pack p q i j k l) * q.value (pack p q i j k l) = _
  obtain ⟨h1,h2,h3,h4⟩ := pack_restrict p q i j k l
  unfold Term.value
  rw [h1,h2,h3,h4]
  unfold first second third fourth
  ring

def middle : ℤ :=
  ∑ i, ∑ l, (∑ j, first p q i j * fourth p q j l) *
    (∑ k, third p q i k * second p q k l)

def outer : ℤ :=
  ∑ j, ∑ k, (∑ i, first p q i j * third p q i k) *
    (∑ l, second p q k l * fourth p q j l)

/-- Select the middle elimination when both removed regions meet the size bound. -/
def pair : ℤ :=
  let threshold := (d + 5) / 6
  if threshold ≤ (b p.cut q.cut).card ∧ threshold ≤ (c p.cut q.cut).card
    then middle p q else outer p q

theorem middle_correct : middle p q = BooleanVerification.Vector.dot p.value q.value := by
  unfold middle
  rw [← BooleanVerification.contract_middle (first p q) (second p q) (third p q) (fourth p q),
    unpacked_inner]
  let H := fun i j k l => first p q i j * second p q k l * third p q i k * fourth p q j l
  change (∑ i, ∑ l, ∑ j, ∑ k, H i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, H i j k l
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j, ∑ l, ∑ k, H i j k l := sum_swap _
    _ = _ := Finset.sum_congr rfl fun j _ => sum_swap _

theorem outer_correct : outer p q = BooleanVerification.Vector.dot p.value q.value := by
  unfold outer
  rw [← BooleanVerification.contract_outer (first p q) (second p q) (third p q) (fourth p q),
    ← BooleanVerification.same_contraction_sum]
  exact (BooleanVerification.contract_middle _ _ _ _).trans (middle_correct p q)

theorem pair_correct : pair p q = BooleanVerification.Vector.dot p.value q.value := by
  unfold pair
  dsimp only
  split <;> first | exact middle_correct p q | exact outer_correct p q

end Pair

namespace Circuit
variable {d s : ℕ} {w : Width d} (C : Circuit w s)

def schoolbook : ℤ := ∑ u : C.Marker, ∑ v : C.Marker, pair (C.factors u) (C.factors v)

theorem schoolbook_correct (hd : 2 ≤ d) : C.schoolbook = BooleanVerification.Vector.norm C.outputCoeff := by
  have h : C.outputCoeff = fun x => ∑ v : C.Marker, (C.factors v).value x :=
    funext (C.frontier_correct hd)
  unfold schoolbook BooleanVerification.Vector.norm
  rw [h, BooleanVerification.ordered_pair_accumulation]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  exact pair_correct _ _

end Circuit
end ExactNorm
