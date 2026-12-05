import BooleanVerification.Kernel
import BooleanVerification.Records

set_option warningAsError true

namespace BooleanVerification.Examples

def mixed (out : Fin 7) : Circuit 2 7 where
  output := out
  gate i := match i with
    | ⟨0, _⟩ => .input 0
    | ⟨1, _⟩ => .input 1
    | ⟨2, _⟩ => .and ⟨0, by change 0 < 2; decide⟩ ⟨1, by change 1 < 2; decide⟩
    | ⟨3, _⟩ => .or ⟨0, by change 0 < 3; decide⟩ ⟨1, by change 1 < 3; decide⟩
    | ⟨4, _⟩ => .not ⟨2, by change 2 < 4; decide⟩
    | ⟨5, _⟩ => .or ⟨3, by change 3 < 5; decide⟩ ⟨4, by change 4 < 5; decide⟩
    | ⟨6, _⟩ => .and ⟨2, by change 2 < 6; decide⟩ ⟨4, by change 4 < 6; decide⟩
    | ⟨_ + 7, h⟩ => False.elim (by omega)

def fanout : Circuit 1 12 where
  output := 11
  gate i :=
    if h : 0 < i.val then .and ⟨0, h⟩ ⟨0, h⟩
    else .input 0

def constant (b : Bool) : Circuit 0 1 where
  output := 0
  gate _ := .constant b

def replace {g : ℕ} {ι : Type} (W : Certificate g ι) (i : Fin g) (replacement : Vector ι) :
    Certificate g ι :=
  fun j => if j = i then replacement else W j

def casesChecked : List (String × Bool × Bool) :=
  let C := mixed 6
  let L : Layout 2 (Assignment 2) := Layout.dense
  let W := truth C L
  let records := encode W
  let P : Layout 2 (Assignment 3) := fun x => if x 0 then none else some (fun i => x i.succ)
  let WP := truth C P
  [("correct AND, OR and NOT", accepts C L W, true),
   ("contradictory output passes zero check", acceptsZero C L W, true),
   ("negative AND vector", accepts C L (replace W 2 (fun _ => -1)), false),
   ("non-Boolean OR vector", accepts C L (replace W 3 (fun _ => 2)), false),
   ("wrong Boolean NOT vector", accepts C L (replace W 4 (fun _ => 0)), false),
   ("forged zero output on a satisfiable circuit",
      acceptsZero (mixed 5) L (replace W 5 (fun _ => 0)), false),
   ("honest satisfiable output fails zero check", acceptsZero (mixed 5) L W, false),
   ("missing gate record", acceptsRecords C L (records.drop 1) false, false),
   ("duplicate/missing gate ID at correct length",
      acceptsRecords C L ((0, W 0) :: (0, W 1) :: records.drop 2) false, false),
   ("extra gate record", acceptsRecords C L (records ++ [(7, W 6)]) false, false),
   ("inconsistent contents under correct gate ID",
      acceptsRecords C L (encode (replace W 2 (fun _ => 0))) false, false),
   ("canonical records", acceptsRecords C L records true, true),
   ("high fanout and repeated reference", accepts fanout Layout.dense (truth fanout Layout.dense), true),
   ("correct padded certificate", accepts C P WP, true),
   ("fake padding one at an AND gate", accepts C P (replace WP 2 (fun x => if x 0 then 1 else WP 2 x)), false),
   ("fake padding one at a NOT gate", accepts C P (replace WP 4 (fun x => if x 0 then 1 else WP 4 x)), false),
   ("zero input bits, false constant", acceptsZero (constant false) Layout.dense
      (truth (constant false) Layout.dense), true),
   ("zero input bits, true constant", acceptsZero (constant true) Layout.dense
      (truth (constant true) Layout.dense), false),
   ("actually empty coordinate set", accepts (constant true) (fun x : Fin 0 => Fin.elim0 x)
      (fun _ x => Fin.elim0 x), true),
   ("count zero", acceptsCount C W 0, true),
   ("incorrect count", acceptsCount C W 1, false),
   ("negative claimed count", acceptsCount C W (-1), false),
   ("full count endpoint", acceptsCount (mixed 5) W 4, true),
   ("above full count endpoint", acceptsCount (mixed 5) W 5, false),
   ("zero input bits, full count endpoint", acceptsCount (constant true)
      (truth (constant true) Layout.dense) 1, true),
   ("dense numerical refinement accepts", (verifyWith NormKernel.dense C L W true).isSome, true),
   ("exact always-cutoff kernel rejects",
      (verifyWith (fun _ => none) C L W true).isSome, false),
   ("partial polarization cutoff",
      (Scalar.run (fun w : Vector (Fin 1) =>
        if w 0 = -3 then none else NormKernel.dense w)
        (.dot (fun _ => -3) (fun _ => 1))).isSome, false),
   ("negative odd signed inner product",
      (Scalar.run NormKernel.dense (.dot (fun _ : Fin 1 => -3) (fun _ => 1))) == some (-3), true)]

#eval do
  for (name, actual, expected) in casesChecked do
    unless actual == expected do
      throw (IO.userError s!"{name}: expected {expected}, got {actual}")
    IO.println s!"{name}: {actual}"
  IO.println s!"All {casesChecked.length} executable checks matched."

end BooleanVerification.Examples
