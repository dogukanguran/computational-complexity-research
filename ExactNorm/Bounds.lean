import ExactNorm.Schoolbook

set_option warningAsError true
open scoped BigOperators

namespace ExactNorm.Circuit

variable {d s : ℕ} {w : Width d} (C : Circuit w s)

def OneNorm (i : Fin s) : ℕ := ∑ x, (C.coeff i x).natAbs

def Promised (L : ℕ) : Prop := ∀ i, C.OneNorm i ≤ 2^L

theorem denote_missing (i : Fin s) (x : Point w) (j : Group d) (hj : j ∈ C.shape i)
    (hx : x j = none) : C.denote x i = 0 := by
  induction i using (measure (fun a : Fin s => a.val)).wf.induction with
  | h i ih =>
    have ht := C.typed i
    cases he : C.code i with
    | zero => simp [denote.eq_def C x i, he]
    | scalar z => simp [he] at ht; simp [ht] at hj
    | var a b =>
      simp only [he] at ht
      have hja : j = a := by simpa [ht] using hj
      subst a
      simp [denote.eq_def C x i, he, hx]
    | add l r =>
      have hh := C.add_shapes he
      have hl := ih (before i l) l.isLt (hh.1.symm ▸ hj)
      have hr := ih (before i r) r.isLt (hh.2.symm ▸ hj)
      simp [denote.eq_def C x i, he, hl, hr]
    | mul l r =>
      have hh := C.mul_shapes he
      rcases Finset.mem_union.mp (hh.1.symm ▸ hj) with ha | ha
      · simp [denote.eq_def C x i, he, ih (before i l) l.isLt ha]
      · simp [denote.eq_def C x i, he, ih (before i r) r.isLt ha]

theorem coeff_abs_le (i : Fin s) (x : Coord w (C.shape i)) :
    (C.coeff i x).natAbs ≤ C.OneNorm i := by
  classical
  have h := Finset.sum_erase_add (s := Finset.univ) (fun t => (C.coeff i t).natAbs)
    (Finset.mem_univ x)
  dsimp only at h
  unfold OneNorm
  omega

theorem denote_bound (L : ℕ) (H : C.Promised L) (x : Point w) (i : Fin s) :
    (C.denote x i).natAbs ≤ 2^L := by
  classical
  by_cases h : ∃ j ∈ C.shape i, x j = none
  · obtain ⟨j,hj,he⟩ := h
    rw [C.denote_missing i x j hj he]
    simp
  · have available (j : {j // j ∈ C.shape i}) : ∃ a, x j.val = some a := by
      cases hval : x j.val with
      | none => exact (h ⟨j.val,j.property,hval⟩).elim
      | some a => exact ⟨a,rfl⟩
    let t : Coord w (C.shape i) := fun j => Classical.choose (available j)
    have agree : Agrees (C.shape i) (extend t) x := by
      intro j hj
      simpa [extend,hj,t] using (Classical.choose_spec (available ⟨j,hj⟩)).symm
    rw [← C.denote_local i _ _ agree]
    exact (C.coeff_abs_le i t).trans (H i)

def QBound (L k : ℕ) : ℕ := 2 ^ ((L+1)*k)

theorem qBound_step (L k : ℕ) : QBound L (k+1) = 2 ^ (L+1) * QBound L k := by
  unfold QBound
  rw [Nat.mul_succ, pow_add, Nat.mul_comm]

theorem qBound_mono (L : ℕ) {i j : ℕ} (h : i ≤ j) : QBound L i ≤ QBound L j := by
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (L+1) h)

theorem two_le_base (L : ℕ) : 2 ≤ 2^(L+1) := by
  change 2^1 ≤ 2^(L+1)
  exact Nat.pow_le_pow_right (by decide) (show 1 ≤ L+1 by omega)

theorem quotient_bound (L : ℕ) (H : C.Promised L) (x : Point w) (γ i : Fin s) :
    (C.quotient x γ i).natAbs ≤ QBound L (i.val+1) := by
  induction i using (measure (fun a : Fin s => a.val)).wf.induction with
  | h i ih =>
    by_cases hs : C.Light i ∨ ¬ C.shape γ ⊆ C.shape i
    · rw [C.quotient_skip x γ i hs]
      simp
    have hh := (not_or.mp hs).1
    have one_le : 1 ≤ QBound L (i.val+1) := by
      exact qBound_mono L (Nat.zero_le _)
    have two_pow : 2^L ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have scale_left {z t : ℤ} (hz : z.natAbs ≤ QBound L i.val) (ht : t.natAbs ≤ 2^L) :
        (z*t).natAbs ≤ QBound L (i.val+1) := by
      rw [Int.natAbs_mul, qBound_step, Nat.mul_comm (2^(L+1))]
      exact Nat.mul_le_mul hz (ht.trans two_pow)
    cases he : C.code i with
    | zero => simp [quotient.eq_def C x γ i, he]
    | scalar z => simp [quotient.eq_def C x γ i, he]
    | var j a => simp [quotient.eq_def C x γ i, he]
    | add l r =>
      rw [C.quotient_add x γ he hh]
      have hlo := (ih (before i l) l.isLt).trans (qBound_mono L l.isLt)
      have hro := (ih (before i r) r.isLt).trans (qBound_mono L r.isLt)
      calc
        _ ≤ _ := Int.natAbs_add_le _ _
        _ ≤ QBound L i.val + QBound L i.val := Nat.add_le_add hlo hro
        _ ≤ _ := by
          rw [← two_mul, qBound_step]
          exact Nat.mul_le_mul_right _ (two_le_base L)
    | mul l r =>
      by_cases hl : C.Light (before i l)
      · by_cases hr : C.Light (before i r)
        · rw [C.quotient_marker x γ he hh hl hr]
          split <;> simp [one_le]
        · rw [C.quotient_extend_right x γ he hh hl hr, mul_comm]
          exact scale_left ((ih (before i r) r.isLt).trans (qBound_mono L r.isLt))
            (C.denote_bound L H x _)
      · rw [C.quotient_extend_left x γ he hh hl]
        exact scale_left ((ih (before i l) l.isLt).trans (qBound_mono L l.isLt))
          (C.denote_bound L H x _)

def cap (s L : ℕ) : ℕ := 2^((s+1)*(L+1)+2)

theorem bound_cap (s L : ℕ) : QBound L (s+1) ≤ cap s L := by
  unfold QBound cap
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm (L+1)]
  omega

theorem light_cap (L : ℕ) (H : C.Promised L) (x : Point w) (i : Fin s) :
    (C.denote x i).natAbs ≤ cap s L := by
  apply (C.denote_bound L H x i).trans
  apply (Nat.pow_le_pow_right (by decide) (Nat.le_succ L)).trans
  simpa only [QBound, Nat.mul_one] using
    (qBound_mono L (show 1 ≤ s+1 by omega)).trans (bound_cap s L)

theorem quotient_cap (L : ℕ) (H : C.Promised L) (x : Point w) (γ i : Fin s) :
    (C.quotient x γ i).natAbs ≤ cap s L :=
  (C.quotient_bound L H x γ i).trans ((qBound_mono L (show i.val+1 ≤ s+1 by omega)).trans (bound_cap s L))

theorem attached_cap (L : ℕ) (H : C.Promised L) (x : Point w) (γ : C.Marker) :
    (C.denote x (C.splitMarker γ).small * C.quotient x γ.val C.output).natAbs ≤ cap s L := by
  rw [Int.natAbs_mul]
  apply (Nat.mul_le_mul (C.denote_bound L H x _) ((C.quotient_bound L H x _ _).trans
    (qBound_mono L C.output.isLt))).trans
  have h : 2^L * QBound L s ≤ QBound L (s+1) := by
    rw [qBound_step]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  exact h.trans (bound_cap s L)

end ExactNorm.Circuit
