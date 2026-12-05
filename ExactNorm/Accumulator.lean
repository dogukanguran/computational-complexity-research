import ExactNorm.Structural

set_option warningAsError true
open scoped BigOperators

namespace ExactNorm

theorem combine_success_capped {M : ℕ} {op : ℤ → ℤ → ℤ} {u v : Option ℤ} {z : ℤ}
    (h : combine M op u v = some z) : z.natAbs ≤ M := by
  cases u <;> cases v <;> simp [combine] at h
  exact success_capped h

theorem signed_sum_bound {α : Type} (S : Finset α) (f : α → ℤ) (M : ℕ)
    (h : ∀ x ∈ S, (f x).natAbs ≤ M) : (∑ x ∈ S, f x).natAbs ≤ S.card * M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hs ih =>
    have hx := h x (Finset.mem_insert_self _ _)
    have hS : ∀ y ∈ S, (f y).natAbs ≤ M := fun _ hy => h _ (Finset.mem_insert_of_mem hy)
    rw [Finset.sum_insert hs, Finset.card_insert_of_not_mem hs]
    calc
      _ ≤ (f x).natAbs + (∑ y ∈ S, f y).natAbs := Int.natAbs_add_le _ _
      _ ≤ M + S.card * M := Nat.add_le_add hx (ih hS)
      _ = _ := by rw [Nat.add_mul]; simp [Nat.add_comm]

def Term.Capped {d : ℕ} {w : Width d} (p : Term w) (M : ℕ) : Prop :=
  (∀ x, (p.left x).natAbs ≤ M) ∧ (∀ x, (p.right x).natAbs ≤ M)

theorem pair_abs {d : ℕ} {w : Width d} {p q : Term w} {M : ℕ}
    (hp : p.Capped M) (hq : q.Capped M) :
    (pair p q).natAbs ≤ Fintype.card (fullCoord w) * M^4 := by
  rw [pair_correct]
  unfold BooleanVerification.Vector.dot Task008.dot
  apply signed_sum_bound
  intro x _
  unfold Term.value
  simp only [Int.natAbs_mul]
  have h := Nat.mul_le_mul
    (Nat.mul_le_mul (hp.1 (restrict (Finset.subset_univ _) x)) (hp.2 (restrict (Finset.subset_univ _) x)))
    (Nat.mul_le_mul (hq.1 (restrict (Finset.subset_univ _) x)) (hq.2 (restrict (Finset.subset_univ _) x)))
  exact h.trans_eq (by ring)

namespace Circuit
variable {d s : ℕ} {w : Width d} (C : Circuit w s)

theorem checkedDenote_capped (L : ℕ) (x : Point w) (i : Fin s) (z : ℤ)
    (hz : C.checkedDenote L x i = some z) : z.natAbs ≤ cap s L := by
  rw [checkedDenote.eq_def C L x i] at hz
  cases he : C.code i <;> simp only [he] at hz <;>
    first | exact success_capped hz | exact combine_success_capped hz

theorem guards_cap_factors (L : ℕ) (hg : C.guards L = true) (γ : C.Marker) :
    (C.factors γ).Capped (cap s L) := by
  have hf : C.factorsOK L γ = true := by
    unfold guards at hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact hg.2 γ
  simp only [factorsOK, Bool.and_eq_true, decide_eq_true_eq] at hf
  constructor
  · intro x
    have hs := hf.1 x
    let p := C.splitMarker γ
    cases he : C.checkedDenote L (extend x) p.big with
    | none => change (C.checkedDenote L (extend x) p.big).isSome = true at hs; simp [he] at hs
    | some z =>
      have eq := (C.checkedDenote_spec L (extend x) p.big).1 z he
      change (C.denote (extend x) p.big).natAbs ≤ _
      rw [← eq]
      exact C.checkedDenote_capped L _ _ z he
  · intro x
    have hs := hf.2 x
    cases he : C.checkedAttached L γ x with
    | none => simp [he] at hs
    | some z =>
      rw [← (C.checkedAttached_spec L γ x).1 z he]
      rw [checkedAttached] at he
      exact combine_success_capped he

/-- Any partial ordered-pair accumulation satisfies the same bound. -/
theorem signed_partial_bound (L m : ℕ) (hw : ∀ j, w j ≤ m)
    (hg : C.guards L = true) (I : Finset C.Marker) (J : C.Marker → Finset C.Marker) :
    (∑ i ∈ I, ∑ j ∈ J i, pair (C.factors i) (C.factors j)).natAbs ≤
      s*s * m^d * (cap s L)^4 := by
  have hM := C.marker_count
  have fullSize : Fintype.card (fullCoord w) ≤ m^d := by
    simpa using coord_bound w m hw (Finset.univ : Shape d)
  have subsetCount (S : Finset C.Marker) : S.card ≤ s :=
    (Finset.card_le_univ S).trans hM
  have inner (i : C.Marker) :
      (∑ j ∈ J i, pair (C.factors i) (C.factors j)).natAbs ≤ s * (m^d * (cap s L)^4) := by
    apply (signed_sum_bound (J i) _ (m^d * (cap s L)^4) ?_).trans
      (Nat.mul_le_mul_right _ (subsetCount _))
    intro j _
    exact (pair_abs (C.guards_cap_factors L hg i) (C.guards_cap_factors L hg j)).trans
      (Nat.mul_le_mul_right _ fullSize)
  exact (signed_sum_bound I _ _ (fun i _ => inner i)).trans
    ((Nat.mul_le_mul_right _ (subsetCount I)).trans_eq (by ring))

end Circuit
end ExactNorm
