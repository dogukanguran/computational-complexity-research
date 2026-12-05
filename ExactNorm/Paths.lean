import ExactNorm.Bounds

set_option warningAsError true

namespace ExactNorm.Circuit
variable {d s : ℕ} {w : Width d} (C : Circuit w s)

/-- Count edge paths in the marker recurrence, retaining repeated edge occurrences. -/
def pathCount (γ i : Fin s) : ℕ :=
  if C.Light i ∨ ¬ C.shape γ ⊆ C.shape i then 0 else
    match C.code i with
    | .add l r => pathCount γ (before i l) + pathCount γ (before i r)
    | .mul l r =>
      if C.Light (before i l) then
        if C.Light (before i r) then if γ = i then 1 else 0
        else pathCount γ (before i r)
      else pathCount γ (before i l)
    | _ => 0
termination_by i.val
decreasing_by all_goals simp only [before]; exact Fin.isLt _

theorem path_count_bound (γ i : Fin s) : C.pathCount γ i ≤ 2^i.val := by
  induction i using (measure (fun j : Fin s => j.val)).wf.induction with
  | h i ih =>
    have below (j : Fin i.val) : C.pathCount γ (before i j) ≤ 2^(i.val-1) := by
      apply (ih (before i j) j.isLt).trans
      apply Nat.pow_le_pow_right (by decide)
      change j.val ≤ i.val-1
      have hj := j.isLt
      omega
    have one : 1 ≤ (2:ℕ)^i.val := by
      change (2:ℕ)^0 ≤ 2^i.val
      exact Nat.pow_le_pow_right (by decide) (Nat.zero_le _)
    rw [pathCount.eq_def C γ i]
    by_cases hs : C.Light i ∨ ¬ C.shape γ ⊆ C.shape i
    · simp [hs]
    rw [if_neg hs]
    cases he : C.code i with
    | zero => simp
    | scalar z => simp
    | var j a => simp
    | add l r =>
      change C.pathCount γ (before i l) + C.pathCount γ (before i r) ≤ _
      have hi : i.val-1+1 = i.val := by have := l.isLt; omega
      calc
        _ ≤ 2^(i.val-1) + 2^(i.val-1) := Nat.add_le_add (below l) (below r)
        _ = 2^(i.val-1+1) := by rw [pow_succ]; omega
        _ = 2^i.val := congrArg (fun k : ℕ => 2^k) hi
    | mul l r =>
      by_cases hl : C.Light (before i l)
      · by_cases hr : C.Light (before i r)
        · by_cases h : γ = i <;> simp [hl,hr,h,one]
        · change (if C.Light (before i l) then
              if C.Light (before i r) then if γ = i then 1 else 0 else C.pathCount γ (before i r)
            else C.pathCount γ (before i l)) ≤ _
          simp only [if_pos hl, if_neg hr]
          exact (ih (before i r) r.isLt).trans (Nat.pow_le_pow_right (by decide) r.isLt.le)
      · change (if C.Light (before i l) then
            if C.Light (before i r) then if γ = i then 1 else 0 else C.pathCount γ (before i r)
          else C.pathCount γ (before i l)) ≤ _
        simp only [if_neg hl]
        exact (ih (before i l) l.isLt).trans (Nat.pow_le_pow_right (by decide) l.isLt.le)

theorem path_count_circuit (γ i : Fin s) : C.pathCount γ i ≤ 2^s :=
  (C.path_count_bound γ i).trans (Nat.pow_le_pow_right (by decide) i.isLt.le)

end ExactNorm.Circuit
