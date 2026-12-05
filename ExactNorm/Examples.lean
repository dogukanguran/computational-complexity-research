import ExactNorm.Raw
import ExactNorm.Structural
import ExactNorm.Paths

set_option warningAsError true

namespace ExactNorm.Examples

def unequal : Width 4 := fun j => if j.val = 1 then 1 else if j.val = 2 then 3 else 2

def crossingRows : Array (Shape 4 × Raw unequal) :=
  #[({0}, .var 0 ⟨0, by decide⟩), ({1}, .var 1 ⟨0, by decide⟩), ({2}, .var 2 ⟨1, by decide⟩), ({3}, .var 3 ⟨1, by decide⟩),
    ({0,1}, .mul 0 1), ({2,3}, .mul 2 3), (Finset.univ, .mul 4 5),
    ({0,2}, .mul 0 2), ({1,3}, .mul 1 3), (Finset.univ, .mul 7 8),
    (Finset.univ, .add 6 9), (Finset.univ, .add 10 10),
    (∅, .scalar (-1)), (Finset.univ, .mul 12 9), (Finset.univ, .add 6 13),
    (Finset.univ, .zero)]

def unitWidth : Width 2 := fun _ => 1

def cancellationRows : Array (Shape 2 × Raw unitWidth) :=
  #[({0}, .var 0 ⟨0, by decide⟩), ({1}, .var 1 ⟨0, by decide⟩),
    (Finset.univ, .mul 0 1), (Finset.univ, .mul 0 1),
    (∅, .scalar (-1)), (Finset.univ, .mul 3 4),
    (Finset.univ, .add 2 5), (Finset.univ, .add 6 6),
    (Finset.univ, .add 7 7), (Finset.univ, .add 8 8),
    (Finset.univ, .add 9 9)]

def scalarRows : Array (Shape 2 × Raw unitWidth) :=
  #[({0}, .var 0 ⟨0, by decide⟩), ({1}, .var 1 ⟨0, by decide⟩), (Finset.univ, .mul 0 1),
    (∅, .scalar 2), (Finset.univ, .mul 2 3),
    (∅, .mul 3 3), (Finset.univ, .mul 2 5)]

def oversizedRows : Array (Shape 2 × Raw unitWidth) :=
  #[(∅, .scalar 2), (∅, .mul 0 0), (∅, .mul 1 1), (∅, .mul 2 2),
    (∅, .mul 3 3), (∅, .mul 4 4), (Finset.univ, .zero)]

def literalRows : Array (Shape 2 × Raw unitWidth) :=
  #[(∅, .scalar (-3)), (Finset.univ, .zero)]

def emptyWidth : Width 2 := fun j => if j.val = 0 then 1 else 0

def emptyGroupRows : Array (Shape 2 × Raw emptyWidth) :=
  #[({0}, .var 0 ⟨0, by decide⟩), ({1}, .zero), (Finset.univ, .mul 0 1)]

def result {d : ℕ} {w : Width d} (rows : Array (Shape d × Raw w)) (out L : ℕ)
    (norm : ℤ) (guarded : Option ℤ) : Bool :=
  match validate rows out with
  | none => false
  | some C =>
    let dense := BooleanVerification.Vector.norm C.outputCoeff
    C.schoolbook == dense && C.storedSchoolbook == dense && dense == norm &&
      C.guardedNorm L == guarded

def repeatedPaths : Bool :=
  match validate cancellationRows 10 with
  | none => false
  | some C =>
    let i : Fin 11 := 10
    let γ : Fin 11 := 2
    C.pathCount γ i == 16 && C.quotient (fun _ => none) γ i == 16

def malformed : Bool :=
  let forward : Array (Shape 2 × Raw unitWidth) :=
    #[(Finset.univ, .add 0 0)]
  let badAdd : Array (Shape 2 × Raw unitWidth) :=
    #[({0}, .var 0 ⟨0, by decide⟩), ({1}, .var 1 ⟨0, by decide⟩), (Finset.univ, .add 0 1)]
  let overlap : Array (Shape 2 × Raw unitWidth) :=
    #[({0}, .var 0 ⟨0, by decide⟩), (Finset.univ, .mul 0 0)]
  (validate forward 0).isNone && (validate badAdd 2).isNone &&
    (validate overlap 1).isNone && (validate scalarRows 90).isNone &&
    (validate scalarRows 0).isNone

def checks : List (String × Bool) :=
  [("same cut and empty off-diagonal regions", result crossingRows 6 1 1 (some 1)),
   ("crossing cuts and unequal widths", result crossingRows 10 1 4 (some 4)),
   ("same and crossing pairs, repeated edge", result crossingRows 11 2 16 (some 16)),
   ("signed cross-cut cancellation", result crossingRows 14 2 0 (some 0)),
   ("typed heavy zero output", result crossingRows 15 2 0 (some 0)),
   ("large marker quotients despite zero output", result cancellationRows 10 1 0 (some 0)),
   ("marker path multiplicity and coefficient equal 16", repeatedPaths),
   ("genuine empty group has no full coordinates", result emptyGroupRows 2 1 0 (some 0)),
   ("honest literal and gate norm at 2^L", result (scalarRows.extract 0 5) 4 1 4 (some 4)),
   ("off-promise return still exact", result scalarRows 6 1 16 (some 16)),
   ("oversized unused intermediate cuts off", result oversizedRows 6 1 0 none),
   ("oversized signed literal cuts off", result literalRows 1 1 0 none),
   ("coefficient cap endpoint", bounded (Circuit.cap 3 1) (-1024) == some (-1024)),
   ("coefficient cap plus one", (bounded (Circuit.cap 3 1) 1025).isNone),
   ("arithmetic cutoff propagates", (combine 4 (. * .) (some 1) none).isNone),
   ("invalid references, addition, overlap and output", malformed)]

#eval do
  for (name, ok) in checks do
    unless ok do
      throw (IO.userError s!"Failed: {name}")
    IO.println s!"PASS {name}"
  IO.println s!"All {checks.length} schoolbook regression checks matched."

end ExactNorm.Examples
