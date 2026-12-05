import ExactNorm.Typed

set_option warningAsError true
open scoped BigOperators

namespace ExactNorm.Circuit

variable {d s : ℕ} {w : Width d} (C : Circuit w s)

def Light (i : Fin s) : Prop := 3 * (C.shape i).card ≤ 2*d
instance (i : Fin s) : Decidable (C.Light i) := inferInstanceAs (Decidable (_ ≤ _))

def IsMarker (i : Fin s) : Prop :=
  match C.code i with
  | .mul l r => ¬ C.Light i ∧ C.Light (before i l) ∧ C.Light (before i r)
  | _ => False

instance (i : Fin s) : Decidable (C.IsMarker i) := by
  unfold IsMarker
  split <;> infer_instance

abbrev Marker := {i : Fin s // C.IsMarker i}

theorem marker_count : Fintype.card C.Marker ≤ s := by
  exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin s)

theorem output_heavy (hd : 2 ≤ d) : ¬ C.Light C.output := by
  simp [Light, C.full]
  omega

theorem leaf_light_scalar {i : Fin s} {z : ℤ} (h : C.code i = .scalar z) : C.Light i := by
  have ht : C.shape i = ∅ := by simpa only [h] using C.typed i
  simp [Light, ht]

theorem leaf_light_var (hd : 2 ≤ d) {i : Fin s} {j : Group d} {a : Fin (w j)}
    (h : C.code i = .var j a) : C.Light i := by
  have ht : C.shape i = {j} := by simpa only [h] using C.typed i
  simp [Light, ht]
  omega

theorem mul_card {i : Fin s} {l r : Fin i.val} (h : C.code i = .mul l r) :
    (C.shape i).card = (C.shape (before i l)).card + (C.shape (before i r)).card := by
  let ht := C.mul_shapes h
  rw [← ht.1, Finset.card_union_of_disjoint ht.2]

theorem other_light {i : Fin s} {l r : Fin i.val} (h : C.code i = .mul l r) :
    C.Light (before i l) ∨ C.Light (before i r) := by
  have hc := C.mul_card h
  have ht : (C.shape i).card ≤ d := (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  unfold Light
  omega

/-- The scalar recurrence at a coordinate. A marker is a terminal in this recurrence. -/
def quotient (x : Point w) (γ i : Fin s) : ℤ :=
  if C.Light i ∨ ¬ C.shape γ ⊆ C.shape i then 0 else
    match C.code i with
    | .add l r => quotient x γ (before i l) + quotient x γ (before i r)
    | .mul l r =>
      if C.Light (before i l) then
        if C.Light (before i r) then
          if γ = i then 1 else 0
        else C.denote x (before i l) * quotient x γ (before i r)
      else quotient x γ (before i l) * C.denote x (before i r)
    | _ => 0
termination_by i.val
decreasing_by all_goals simp only [before]; exact Fin.isLt _

theorem quotient_skip (x : Point w) (γ i : Fin s)
    (h : C.Light i ∨ ¬ C.shape γ ⊆ C.shape i) : C.quotient x γ i = 0 := by
  rw [quotient.eq_def, if_pos h]

theorem quotient_add (x : Point w) (γ : Fin s) {i : Fin s} {l r : Fin i.val}
    (h : C.code i = .add l r) (hi : ¬ C.Light i) :
    C.quotient x γ i = C.quotient x γ (before i l) + C.quotient x γ (before i r) := by
  obtain ⟨hl, hr⟩ := C.add_shapes h
  by_cases hs : C.shape γ ⊆ C.shape i
  · rw [quotient.eq_def C x γ i, if_neg (not_or.mpr ⟨hi, not_not.mpr hs⟩), h]
  · have hsl : ¬ C.shape γ ⊆ C.shape (before i l) := by simpa [hl] using hs
    have hsr : ¬ C.shape γ ⊆ C.shape (before i r) := by simpa [hr] using hs
    simp [C.quotient_skip x γ _ (Or.inr hs), C.quotient_skip x γ _ (Or.inr hsl),
      C.quotient_skip x γ _ (Or.inr hsr)]

theorem quotient_marker (x : Point w) (γ : Fin s) {i : Fin s} {l r : Fin i.val}
    (h : C.code i = .mul l r) (hi : ¬ C.Light i)
    (hl : C.Light (before i l)) (hr : C.Light (before i r)) :
    C.quotient x γ i = if γ = i then 1 else 0 := by
  by_cases he : γ = i
  · subst γ
    rw [quotient.eq_def C x i i]
    simp [hi, h, hl, hr]
  · rw [quotient.eq_def C x γ i]
    by_cases hs : C.shape γ ⊆ C.shape i <;> simp [hi, hs, h, hl, hr, he]

theorem quotient_extend_left (x : Point w) (γ : Fin s) {i : Fin s} {l r : Fin i.val}
    (h : C.code i = .mul l r) (hi : ¬ C.Light i) (hl : ¬ C.Light (before i l)) :
    C.quotient x γ i = C.quotient x γ (before i l) * C.denote x (before i r) := by
  by_cases hs : C.shape γ ⊆ C.shape i
  · rw [quotient.eq_def C x γ i]
    simp [hi, hs, h, hl]
  · have hsub : C.shape (before i l) ⊆ C.shape i :=
      (C.mul_shapes h).1 ▸ Finset.subset_union_left
    have hsl : ¬ C.shape γ ⊆ C.shape (before i l) := fun a => hs (a.trans hsub)
    simp [C.quotient_skip x γ _ (Or.inr hs), C.quotient_skip x γ _ (Or.inr hsl)]

theorem quotient_extend_right (x : Point w) (γ : Fin s) {i : Fin s} {l r : Fin i.val}
    (h : C.code i = .mul l r) (hi : ¬ C.Light i) (hl : C.Light (before i l))
    (hr : ¬ C.Light (before i r)) :
    C.quotient x γ i = C.denote x (before i l) * C.quotient x γ (before i r) := by
  by_cases hs : C.shape γ ⊆ C.shape i
  · rw [quotient.eq_def C x γ i]
    simp [hi, hs, h, hl, hr]
  · have hsub : C.shape (before i r) ⊆ C.shape i :=
      (C.mul_shapes h).1 ▸ Finset.subset_union_right
    have hsr : ¬ C.shape γ ⊆ C.shape (before i r) := fun a => hs (a.trans hsub)
    simp [C.quotient_skip x γ _ (Or.inr hs), C.quotient_skip x γ _ (Or.inr hsr)]

theorem heavy_expansion (hd : 2 ≤ d) (x : Point w) (i : Fin s) (hh : ¬ C.Light i) :
    C.denote x i = ∑ γ : C.Marker, C.quotient x γ.val i * C.denote x γ.val := by
  induction i using (measure (fun j : Fin s => j.val)).wf.induction with
  | h i ih =>
    cases he : C.code i with
    | zero =>
      have hq (γ : C.Marker) : C.quotient x γ.val i = 0 := by
        rw [quotient.eq_def C x γ.val i]
        simp [he]
      simp [denote.eq_def C x i, he, hq]
    | scalar z => exact (hh (C.leaf_light_scalar he)).elim
    | var j a => exact (hh (C.leaf_light_var hd he)).elim
    | add l r =>
      obtain ⟨hl, hr⟩ := C.add_shapes he
      have hL : ¬ C.Light (before i l) := by simpa [Light, hl] using hh
      have hR : ¬ C.Light (before i r) := by simpa [Light, hr] using hh
      rw [denote.eq_def C x i, he]
      change C.denote x (before i l) + C.denote x (before i r) = _
      rw [ih (before i l) l.isLt hL, ih (before i r) r.isLt hR, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro γ _
      rw [C.quotient_add x γ.val he hh, add_mul]
    | mul l r =>
      by_cases hL : C.Light (before i l)
      · by_cases hR : C.Light (before i r)
        · have hm : C.IsMarker i := by simp [IsMarker, he, hh, hL, hR]
          let mark : C.Marker := ⟨i, hm⟩
          calc
            _ = C.quotient x mark.val i * C.denote x mark.val := by
                simp [mark, C.quotient_marker x i he hh hL hR]
            _ = _ := by
              symm
              apply Finset.sum_eq_single mark
              · intro γ _ hn
                have hv : γ.val ≠ i := fun h => hn (Subtype.ext h)
                simp [C.quotient_marker x γ.val he hh hL hR, hv]
              · simp
        · rw [denote.eq_def C x i, he]
          change C.denote x (before i l) * C.denote x (before i r) = _
          rw [ih (before i r) r.isLt hR, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro γ _
          rw [C.quotient_extend_right x γ.val he hh hL hR, mul_assoc]
      · rw [denote.eq_def C x i, he]
        change C.denote x (before i l) * C.denote x (before i r) = _
        rw [ih (before i l) l.isLt hL, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro γ _
        rw [C.quotient_extend_left x γ.val he hh hL]
        ring

theorem quotient_local (γ i : Fin s) (x y : Point w)
    (hxy : Agrees (C.shape i \ C.shape γ) x y) :
    C.quotient x γ i = C.quotient y γ i := by
  induction i using (measure (fun j : Fin s => j.val)).wf.induction with
  | h i ih =>
    by_cases hskip : C.Light i ∨ ¬ C.shape γ ⊆ C.shape i
    · rw [C.quotient_skip x γ i hskip, C.quotient_skip y γ i hskip]
    have hh := (not_or.mp hskip).1
    have subset_diff {S : Shape d} (h : S ⊆ C.shape i) : S \ C.shape γ ⊆ C.shape i \ C.shape γ :=
      fun j hj => Finset.mem_sdiff.mpr ⟨h (Finset.mem_sdiff.mp hj).1, (Finset.mem_sdiff.mp hj).2⟩
    have disj_diff {H B : Shape d} (h : C.shape γ ⊆ H) (hs : B ⊆ C.shape i)
        (hdj : Disjoint H B) : B ⊆ C.shape i \ C.shape γ :=
      fun j hj => Finset.mem_sdiff.mpr ⟨hs hj, fun hg => Finset.disjoint_left.mp hdj (h hg) hj⟩
    cases he : C.code i with
    | zero => rw [quotient.eq_def C x γ i, quotient.eq_def C y γ i]; simp [he]
    | scalar z => rw [quotient.eq_def C x γ i, quotient.eq_def C y γ i]; simp [he]
    | var j a => rw [quotient.eq_def C x γ i, quotient.eq_def C y γ i]; simp [he]
    | add l r =>
      obtain ⟨hl, hr⟩ := C.add_shapes he
      rw [C.quotient_add x γ he hh, C.quotient_add y γ he hh,
        ih (before i l) l.isLt (by simpa [hl] using hxy),
        ih (before i r) r.isLt (by simpa [hr] using hxy)]
    | mul l r =>
      obtain ⟨hu, hdj⟩ := C.mul_shapes he
      have sl : C.shape (before i l) ⊆ C.shape i := hu ▸ Finset.subset_union_left
      have sr : C.shape (before i r) ⊆ C.shape i := hu ▸ Finset.subset_union_right
      by_cases hL : C.Light (before i l)
      · by_cases hR : C.Light (before i r)
        · rw [C.quotient_marker x γ he hh hL hR, C.quotient_marker y γ he hh hL hR]
        · rw [C.quotient_extend_right x γ he hh hL hR, C.quotient_extend_right y γ he hh hL hR]
          by_cases hS : C.shape γ ⊆ C.shape (before i r)
          · rw [C.denote_local _ x y (hxy.mono (disj_diff hS sl hdj.symm)),
              ih (before i r) r.isLt (hxy.mono (subset_diff sr))]
          · simp [C.quotient_skip x γ _ (Or.inr hS), C.quotient_skip y γ _ (Or.inr hS)]
      · rw [C.quotient_extend_left x γ he hh hL, C.quotient_extend_left y γ he hh hL]
        by_cases hS : C.shape γ ⊆ C.shape (before i l)
        · rw [C.denote_local _ x y (hxy.mono (disj_diff hS sr hdj)),
            ih (before i l) l.isLt (hxy.mono (subset_diff sl))]
        · simp [C.quotient_skip x γ _ (Or.inr hS), C.quotient_skip y γ _ (Or.inr hS)]

/-- A quotient table has only the groups of the containing gate outside the marker. -/
def quotientTable (γ : C.Marker) (i : Fin s) : Table w (C.shape i \ C.shape γ.val) :=
  fun x => C.quotient (extend x) γ.val i

theorem quotient_restrict (γ : C.Marker) (i : Fin s) {S : Shape d}
    (h : C.shape i \ C.shape γ.val ⊆ S) (x : Coord w S) :
    C.quotientTable γ i (restrict h x) = C.quotient (extend x) γ.val i :=
  C.quotient_local γ.val i _ _ (extend_restrict h x)

theorem quotient_width (γ : C.Marker) (i : Fin s) (hs : C.shape γ.val ⊆ C.shape i) :
    3 * (C.shape i \ C.shape γ.val).card < d := by
  have hM : ¬ C.Light γ.val := by
    have h := γ.property
    unfold IsMarker at h
    split at h <;> first | exact h.1 | contradiction
  have hsize : (C.shape i).card ≤ d := (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  rw [Finset.card_sdiff hs]
  have hsizes := Finset.card_le_card hs
  unfold Light at hM
  omega

end ExactNorm.Circuit
