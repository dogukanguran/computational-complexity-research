import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option warningAsError true

open scoped BigOperators

/-- Exact recovery is valid for signed products whenever the positive scale is nonzero. -/
theorem recoverSignedProduct (value scale target : ℤ) (hs : 0 < scale)
    (hv : value = scale * target) :
    value / scale = target ∧ value % scale = 0 := by
  subst value
  constructor
  · exact Int.mul_ediv_cancel_left _ (ne_of_gt hs)
  · simp
