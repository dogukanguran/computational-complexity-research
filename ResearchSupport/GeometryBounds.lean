import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option warningAsError true

/-- The elementary numerical envelope under the real-valued interval hypotheses. -/
theorem analyticEnvelopeScalar (d r : ℝ) (hd : 0 < d) (hlo : d / 3 ≤ r)
    (hhi : r ≤ d / 2) :
    d - r + r ^ 2 / (16 * (d - 3 * r / 2)) ≤ 49 * d / 72 := by
  have hden : 0 < 16 * (d - 3 * r / 2) := by linarith
  have hfactor : 0 ≤ 46 * d / 3 - 25 * r := by linarith
  have hprod : 0 ≤ (r - d / 3) * (46 * d / 3 - 25 * r) :=
    mul_nonneg (sub_nonneg.mpr hlo) hfactor
  have hdiff :
      (49 * d / 72 - (d - r)) * (16 * (d - 3 * r / 2)) - r ^ 2 =
        (r - d / 3) * (46 * d / 3 - 25 * r) := by ring
  have hnum : r ^ 2 ≤ (49 * d / 72 - (d - r)) * (16 * (d - 3 * r / 2)) :=
    sub_nonneg.mp (hdiff.symm ▸ hprod)
  exact add_le_of_le_sub_left ((div_le_iff₀ hden).mpr hnum)

/-- The cleared excess bound used in the rectangular shape calculation. -/
theorem envelopeExcessCleared (b S p : ℝ) (hb : 0 < b) (hS : b < S)
    (hp : b * (S - b) ≤ p) (hbranch : p ≤ b * S) :
    (b * S - p) ^ 2 * (S - b) ≤ b ^ 3 * p := by
  have hx : 0 ≤ b * S - p := sub_nonneg.mpr hbranch
  have hh : b * S - p ≤ b ^ 2 := by linarith [show b * (S - b) = b * S - b ^ 2 by ring]
  have hsq : (b * S - p) ^ 2 ≤ (b ^ 2) ^ 2 := by
    exact pow_le_pow_left₀ hx hh 2
  calc
    _ ≤ (b ^ 2) ^ 2 * (S - b) := mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr hS.le)
    _ = b ^ 3 * (b * (S - b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (pow_nonneg hb.le 3)

/-- Raising the smallest region to half the smaller split increases the excess envelope. -/
theorem quadraticEnvelopeCleared (b r S : ℝ) (hb : 0 ≤ b) (hbr : 2 * b ≤ r)
    (hS : r < 2 * S) :
    b ^ 2 * (S - r / 2) ≤ (r / 2) ^ 2 * (S - b) := by
  have hle : b ≤ r / 2 := by linarith
  have hpos : 0 ≤ S - r / 2 := by linarith
  calc
    _ ≤ (r / 2) ^ 2 * (S - r / 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hle 2) hpos
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
