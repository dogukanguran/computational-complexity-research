import ExactNorm.Bounds
import ExactNorm.Tables

set_option warningAsError true
open scoped BigOperators

namespace ExactNorm

def bounded (M : ℕ) (z : ℤ) : Option ℤ :=
  if z.natAbs ≤ M then some z else none

def combine (M : ℕ) (op : ℤ → ℤ → ℤ) (u v : Option ℤ) : Option ℤ := do
  let a ← u
  let b ← v
  bounded M (op a b)

def Checked (P : Prop) (result : Option ℤ) (expected : ℤ) : Prop :=
  (∀ z, result = some z → z = expected) ∧ (P → result = some expected)

theorem bounded_spec {P : Prop} {M : ℕ} {z : ℤ} (h : P → z.natAbs ≤ M) :
    Checked P (bounded M z) z := by
  constructor
  · intro v hv
    by_cases hb : z.natAbs ≤ M <;> simp_all [bounded, eq_comm]
  · intro hp
    simp [bounded, h hp]

theorem combine_spec {P : Prop} {M : ℕ} {u v : Option ℤ} {a b : ℤ}
    (f : ℤ → ℤ → ℤ) (ha : Checked P u a) (hb : Checked P v b) (h : P → (f a b).natAbs ≤ M) :
    Checked P (combine M f u v) (f a b) := by
  constructor
  · intro z hz
    cases hu : u with
    | none => simp [combine, hu] at hz
    | some l =>
      cases hv : v with
      | none => simp [combine, hu, hv] at hz
      | some r =>
        have he : bounded M (f l r) = some z := by simpa [combine, hu, hv] using hz
        rw [ha.1 l hu, hb.1 r hv] at he
        exact (bounded_spec (P := P) h).1 _ he
  · intro hp
    simp [combine, ha.2 hp, hb.2 hp, bounded, h hp]

theorem success_capped {M : ℕ} {a b : ℤ} (h : bounded M a = some b) :
    b.natAbs ≤ M := by
  by_cases hcap : a.natAbs ≤ M <;> simp_all [bounded]

theorem add_temporary {M : ℕ} (hm : 1 ≤ M) {a b : ℤ}
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) :
    (a+b).natAbs ≤ 2*M^2 := by
  have h := (Int.natAbs_add_le a b).trans (Nat.add_le_add ha hb)
  have hsq : M ≤ M^2 := by simpa [pow_two] using Nat.mul_le_mul_right M hm
  omega

theorem mul_temporary {M : ℕ} {a b : ℤ}
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) :
    (a*b).natAbs ≤ 2*M^2 := by
  rw [Int.natAbs_mul]
  have h := Nat.mul_le_mul ha hb
  rw [← pow_two M] at h
  omega

namespace Circuit
variable {d s : ℕ} {w : Width d} (C : Circuit w s)

def checkedDenote (L : ℕ) (x : Point w) (i : Fin s) : Option ℤ :=
  let M := cap s L
  match C.code i with
  | .zero => bounded M 0
  | .scalar z => bounded M z
  | .var j a => bounded M (if x j = some a then 1 else 0)
  | .add l r => combine M (. + .) (checkedDenote L x (before i l)) (checkedDenote L x (before i r))
  | .mul l r => combine M (. * .) (checkedDenote L x (before i l)) (checkedDenote L x (before i r))
termination_by i.val
decreasing_by all_goals simp only [before]; exact Fin.isLt _

theorem checkedDenote_spec (L : ℕ) (x : Point w) (i : Fin s) :
    Checked (C.Promised L) (C.checkedDenote L x i) (C.denote x i) := by
  induction i using (measure (fun a : Fin s => a.val)).wf.induction with
  | h i ih =>
    have hc := fun H => C.light_cap L H x i
    rw [checkedDenote.eq_def C L x i, denote.eq_def C x i]
    rw [denote.eq_def C x i] at hc
    cases he : C.code i <;> simp only [he] at hc
    · exact bounded_spec hc
    · exact bounded_spec hc
    · exact bounded_spec hc
    · rename_i l r
      exact combine_spec _ (ih _ l.isLt) (ih _ r.isLt) hc
    · rename_i l r
      exact combine_spec _ (ih _ l.isLt) (ih _ r.isLt) hc

def checkedQuotient (L : ℕ) (x : Point w) (γ i : Fin s) : Option ℤ :=
  let M := cap s L
  if C.Light i ∨ ¬ C.shape γ ⊆ C.shape i then bounded M 0 else
    match C.code i with
    | .add l r => combine M (. + .)
        (checkedQuotient L x γ (before i l)) (checkedQuotient L x γ (before i r))
    | .mul l r =>
      if C.Light (before i l) then
        if C.Light (before i r) then bounded M (if γ = i then 1 else 0)
        else combine M (. * .) (C.checkedDenote L x (before i l)) (checkedQuotient L x γ (before i r))
      else combine M (. * .) (checkedQuotient L x γ (before i l)) (C.checkedDenote L x (before i r))
    | _ => bounded M 0
termination_by i.val
decreasing_by all_goals simp only [before]; exact Fin.isLt _

theorem checkedQuotient_spec (L : ℕ) (x : Point w) (γ i : Fin s) :
    Checked (C.Promised L) (C.checkedQuotient L x γ i) (C.quotient x γ i) := by
  induction i using (measure (fun a : Fin s => a.val)).wf.induction with
  | h i ih =>
    have hc := fun H => C.quotient_cap L H x γ i
    rw [checkedQuotient.eq_def C L x γ i, quotient.eq_def C x γ i]
    rw [quotient.eq_def C x γ i] at hc
    dsimp only
    by_cases hskip : C.Light i ∨ ¬ C.shape γ ⊆ C.shape i
    · simp only [if_pos hskip] at hc ⊢
      exact bounded_spec hc
    simp only [if_neg hskip] at hc ⊢
    cases he : C.code i <;> simp only [he] at hc
    · exact bounded_spec hc
    · exact bounded_spec hc
    · exact bounded_spec hc
    · rename_i l r
      exact combine_spec _ (ih _ l.isLt) (ih _ r.isLt) hc
    · rename_i l r
      by_cases hl : C.Light (before i l)
      · simp only [if_pos hl] at hc ⊢
        by_cases hr : C.Light (before i r)
        · simp only [if_pos hr] at hc ⊢
          exact bounded_spec hc
        · simp only [if_neg hr] at hc ⊢
          exact combine_spec _ (C.checkedDenote_spec L x _) (ih _ r.isLt) hc
      · simp only [if_neg hl] at hc ⊢
        exact combine_spec _ (ih _ l.isLt) (C.checkedDenote_spec L x _) hc

def literalOK (L : ℕ) (i : Fin s) : Bool :=
  match C.code i with
  | .scalar z => decide (z.natAbs ≤ 2^L)
  | _ => true

def stageOK (L : ℕ) (i : Fin s) : Bool :=
  if C.Light i then
    decide (∀ x : Coord w (C.shape i), (C.checkedDenote L (extend x) i).isSome)
  else
    decide (∀ γ : C.Marker,
      (if C.shape γ.val ⊆ C.shape i then
        decide (∀ x : Coord w (C.shape i \ C.shape γ.val),
          (C.checkedQuotient L (extend x) γ.val i).isSome)
      else true) = true)

def checkedAttached (L : ℕ) (γ : C.Marker) (x : Coord w ((C.factors γ).cutᶜ)) : Option ℤ :=
  let p := C.splitMarker γ
  combine (cap s L) (. * .) (C.checkedDenote L (extend x) p.small)
    (C.checkedQuotient L (extend x) γ.val C.output)

theorem checkedAttached_spec (L : ℕ) (γ : C.Marker) (x : Coord w ((C.factors γ).cutᶜ)) :
    Checked (C.Promised L) (C.checkedAttached L γ x) ((C.factors γ).right x) :=
  combine_spec _ (C.checkedDenote_spec L _ _) (C.checkedQuotient_spec L _ _ _)
    (fun H => C.attached_cap L H _ _)

def factorsOK (L : ℕ) (γ : C.Marker) : Bool :=
  let p := C.splitMarker γ
  decide (∀ x : Coord w ((C.factors γ).cut), (C.checkedDenote L (extend x) p.big).isSome)
  && decide (∀ x : Coord w ((C.factors γ).cutᶜ), (C.checkedAttached L γ x).isSome)

def guards (L : ℕ) : Bool :=
  (List.ofFn (C.literalOK L)).all id && (List.ofFn (C.stageOK L)).all id &&
    decide (∀ γ : C.Marker, C.factorsOK L γ)

theorem literal_ok (L : ℕ) (H : C.Promised L) (i : Fin s) : C.literalOK L i = true := by
  unfold literalOK
  cases he : C.code i <;> simp only [he]
  rename_i z
  have h := C.denote_bound L H (fun _ => none) i
  rw [denote.eq_def C (fun _ => none) i, he] at h
  exact decide_eq_true h

theorem stage_ok (L : ℕ) (H : C.Promised L) (i : Fin s) : C.stageOK L i = true := by
  unfold stageOK
  split
  · apply decide_eq_true
    intro x
    rw [(C.checkedDenote_spec L _ i).2 H]
    rfl
  · apply decide_eq_true
    intro γ
    split
    · apply decide_eq_true
      intro x
      rw [(C.checkedQuotient_spec L _ γ.val i).2 H]
      rfl
    · rfl

theorem factors_ok (L : ℕ) (H : C.Promised L) (γ : C.Marker) : C.factorsOK L γ = true := by
  simp only [factorsOK, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro x
    rw [(C.checkedDenote_spec L _ (C.splitMarker γ).big).2 H]
    rfl
  · intro x
    rw [(C.checkedAttached_spec L γ x).2 H]
    rfl

theorem guards_ok (L : ℕ) (H : C.Promised L) : C.guards L = true := by
  simp [guards, List.all_eq_true, C.literal_ok L H, C.stage_ok L H, C.factors_ok L H]

/-- The numerical contraction phase starts after all preprocessing checks succeed. -/
def guardedNorm (L : ℕ) : Option ℤ :=
  if C.guards L then some C.storedSchoolbook else none

theorem guarded_exact (hd : 2 ≤ d) (L : ℕ) (z : ℤ)
    (h : C.guardedNorm L = some z) : z = BooleanVerification.Vector.norm C.outputCoeff := by
  by_cases hg : C.guards L = true
  · have hz : C.storedSchoolbook = z := by simpa [guardedNorm,hg] using h
    exact hz.symm.trans (C.stored_eq.trans (C.schoolbook_correct hd))
  · simp [guardedNorm,hg] at h

theorem guarded_promised (hd : 2 ≤ d) (L : ℕ) (H : C.Promised L) :
    C.guardedNorm L = some (BooleanVerification.Vector.norm C.outputCoeff) := by
  simp [guardedNorm,C.guards_ok L H,C.stored_eq,C.schoolbook_correct hd]

end Circuit
end ExactNorm
