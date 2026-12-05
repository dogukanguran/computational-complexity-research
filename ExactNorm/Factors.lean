import ExactNorm.Frontier

set_option warningAsError true
open scoped BigOperators

namespace ExactNorm

def fullCoord {d : ℕ} (w : Width d) := Coord w Finset.univ

instance {d : ℕ} (w : Width d) : Fintype (fullCoord w) :=
  inferInstanceAs (Fintype (Coord w Finset.univ))

structure Term {d : ℕ} (w : Width d) where
  cut : Shape d
  left : Table w cut
  right : Table w cutᶜ

def Term.value {d : ℕ} {w : Width d} (t : Term w) (x : fullCoord w) : ℤ :=
  t.left (restrict (Finset.subset_univ _) x) * t.right (restrict (Finset.subset_univ _) x)

namespace Circuit
variable {d s : ℕ} {w : Width d} (C : Circuit w s)

structure MarkerSplit (γ : Fin s) where
  big : Fin s
  small : Fin s
  cover : C.shape big ∪ C.shape small = C.shape γ
  disjoint : Disjoint (C.shape big) (C.shape small)
  large : 3 * (C.shape big).card > d
  light : C.Light big
  small_light : C.Light small
  product : ∀ x, C.denote x γ = C.denote x big * C.denote x small

def splitMarker (γ : C.Marker) : C.MarkerSplit γ.val := by
  have hmark := γ.property
  unfold IsMarker at hmark
  cases he : C.code γ.val with
  | mul l r =>
    rw [he] at hmark
    obtain ⟨hh, hl, hr⟩ := hmark
    obtain ⟨hunion, hdisj⟩ := C.mul_shapes he
    have hsum := C.mul_card he
    have eval (x : Point w) :
        C.denote x γ.val = C.denote x (before γ.val l) * C.denote x (before γ.val r) := by
      rw [denote.eq_def C x γ.val, he]
    unfold Light at hh
    by_cases hlarge : (C.shape (before γ.val r)).card ≤ (C.shape (before γ.val l)).card
    · exact ⟨_, _, hunion, hdisj, by omega, hl, hr, eval⟩
    · exact ⟨_, _, by simpa only [Finset.union_comm] using hunion, hdisj.symm,
        by omega, hr, hl, fun x => by rw [eval, mul_comm]⟩
  | zero => rw [he] at hmark; contradiction
  | scalar z => rw [he] at hmark; contradiction
  | var j a => rw [he] at hmark; contradiction
  | add l r => rw [he] at hmark; contradiction

def factors (γ : C.Marker) : Term w :=
  let p := C.splitMarker γ
  ⟨C.shape p.big, C.coeff p.big, fun y =>
    C.denote (extend y) p.small * C.quotient (extend y) γ.val C.output⟩

def Balanced {d : ℕ} (S : Shape d) : Prop :=
  d ≤ 3 * S.card ∧ 3 * S.card ≤ 2*d ∧ d ≤ 3 * Sᶜ.card ∧ 3 * Sᶜ.card ≤ 2*d

theorem factors_balanced (γ : C.Marker) : Balanced (C.factors γ).cut := by
  let p := C.splitMarker γ
  change Balanced (C.shape p.big)
  have hb := p.large
  have hl := p.light
  have h := Finset.card_add_card_compl (C.shape p.big)
  rw [Fintype.card_fin] at h
  unfold Light at hl
  unfold Balanced
  omega

theorem factor_value (γ : C.Marker) (x : fullCoord w) :
    (C.factors γ).value x = C.quotient (extend x) γ.val C.output * C.denote (extend x) γ.val := by
  let p := C.splitMarker γ
  let S := C.shape p.big
  have subSmall : C.shape p.small ⊆ Sᶜ := by
    intro j hj
    exact Finset.mem_compl.mpr fun hb => Finset.disjoint_left.mp p.disjoint hb hj
  have subQ : C.shape C.output \ C.shape γ.val ⊆ Sᶜ := by
    intro j hj
    apply Finset.mem_compl.mpr
    intro hb
    apply (Finset.mem_sdiff.mp hj).2
    rw [← p.cover]
    exact Finset.mem_union_left _ hb
  change C.denote (extend (restrict (Finset.subset_univ S) x)) p.big *
    (C.denote (extend (restrict (Finset.subset_univ Sᶜ) x)) p.small *
      C.quotient (extend (restrict (Finset.subset_univ Sᶜ) x)) γ.val C.output) = _
  have hleft := extend_restrict (Finset.subset_univ S) x
  have hright := extend_restrict (Finset.subset_univ Sᶜ) x
  rw [C.denote_local p.big _ _ hleft,
    C.denote_local p.small _ _ (hright.mono subSmall),
    C.quotient_local γ.val C.output _ _ (hright.mono subQ), p.product]
  ring

def outputCoeff : BooleanVerification.Vector (fullCoord w) :=
  fun x => C.denote (extend x) C.output

theorem frontier_correct (hd : 2 ≤ d) (x : fullCoord w) :
    C.outputCoeff x = ∑ γ : C.Marker, (C.factors γ).value x := by
  unfold outputCoeff
  rw [C.heavy_expansion hd (extend x) C.output (C.output_heavy hd)]
  exact Finset.sum_congr rfl fun γ _ => (C.factor_value γ x).symm

end Circuit
end ExactNorm
