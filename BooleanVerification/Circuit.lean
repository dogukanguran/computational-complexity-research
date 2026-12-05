import Mathlib.Algebra.BigOperators.Ring.Finset

set_option warningAsError true

namespace BooleanVerification

abbrev Assignment (n : ℕ) := Fin n → Bool

/-- Operand indices are strictly before the gate being described. -/
inductive Gate (n k : ℕ) where
  | input (bit : Fin n)
  | constant (value : Bool)
  | and (left right : Fin k)
  | or (left right : Fin k)
  | not (child : Fin k)

structure Circuit (n g : ℕ) where
  gate : (i : Fin g) → Gate n i.val
  output : Fin g

namespace Circuit

def before {g : ℕ} (i : Fin g) (j : Fin i.val) : Fin g :=
  ⟨j.val, j.isLt.trans i.isLt⟩

/-- Evaluate a gate on one assignment. Other gates may share either operand. -/
def eval {n g : ℕ} (C : Circuit n g) (x : Assignment n) (i : Fin g) : Bool :=
  match C.gate i with
  | .input b => x b
  | .constant b => b
  | .and l r => C.eval x (before i l) && C.eval x (before i r)
  | .or l r => C.eval x (before i l) || C.eval x (before i r)
  | .not j => !(C.eval x (before i j))
termination_by i.val
decreasing_by all_goals simp only [before]; exact Fin.isLt _

def result {n g : ℕ} (C : Circuit n g) (x : Assignment n) : Bool :=
  C.eval x C.output

end Circuit
end BooleanVerification
