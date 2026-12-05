import Rectangular.Recursion
import Rectangular.Regions

set_option warningAsError true
open scoped BigOperators Rectangular

namespace Rectangular.Examples

def qStrassen : Witness ℚ (Fin 2) (Fin 2) (Fin 2) (Fin 7) :=
  strassen.map (Int.castRingHom ℚ)

def fractional : Witness ℚ (Fin 2) (Fin 2) (Fin 2) (Fin 7) :=
  ⟨fun t p => qStrassen.left t p / 2,qStrassen.right,fun t p => 2*qStrassen.out t p⟩

theorem fractional_valid : fractional.Valid := by
  intro p q z
  have he : fractional.coefficient p q z = qStrassen.coefficient p q z := by
    unfold Witness.coefficient
    apply Finset.sum_congr rfl
    intro t _
    unfold fractional
    ring
  rw [he]
  exact Witness.map_valid (Int.castRingHom ℚ) strassen_valid p q z

def X : Mat ℤ (Fin 2) (Fin 2) := fun p => if p.1 = p.2 then -3 else 2
def Y : Mat ℤ (Fin 2) (Fin 2) := fun p => (p.1.val : ℤ)-2*(p.2.val : ℤ)+1

def smallEmbed : Fin 1 ↪ Fin 2 := ⟨fun _ => 0,fun a b _ => Subsingleton.elim a b⟩

def unevenPlan : Plan ℚ (Fin 1) (Fin 2) (Fin 1) :=
  ⟨2,2,2,7,smallEmbed,Function.Embedding.refl _,smallEmbed,qStrassen⟩

def smallLeft : Mat ℤ (Fin 1) (Fin 2) := fun p => if p.2 = 0 then -2 else 5
def smallRight : Mat ℤ (Fin 2) (Fin 1) := fun p => if p.1 = 0 then 3 else -1

def unitWidth : ExactNorm.Width 2 := fun _ => 1

def scalarRows : Array (ExactNorm.Shape 2 × ExactNorm.Raw unitWidth) :=
  #[({0}, .var 0 ⟨0,by decide⟩),({1}, .var 1 ⟨0,by decide⟩),
    (Finset.univ,.mul 0 1),(∅,.scalar (-2)),(Finset.univ,.mul 2 3),
    (∅,.mul 3 3),(Finset.univ,.mul 2 5)]

def unitEmbed (S : ExactNorm.Shape 2) : ExactNorm.Coord unitWidth S ↪ Fin 2 :=
  ⟨fun _ => 0,fun x y _ => funext fun j => by
    exact @Subsingleton.elim (Fin 1) inferInstance (x j) (y j)⟩

def unitPlan (A B C : ExactNorm.Shape 2) : Plan ℚ
    (ExactNorm.Coord unitWidth A) (ExactNorm.Coord unitWidth B)
    (ExactNorm.Coord unitWidth C) :=
  ⟨2,2,2,7,unitEmbed A,unitEmbed B,unitEmbed C,qStrassen⟩

def plans (p q : ExactNorm.Term unitWidth) : PairPlan p q :=
  ⟨unitPlan _ _ _,unitPlan _ _ _⟩

def normCheck (out L : ℕ) (expected : Option ℤ) : Bool :=
  match ExactNorm.validate scalarRows out with
  | none => false
  | some C =>
    let R := guardedAccelerated C L fun i j => plans (C.factors i) (C.factors j)
    R == expected && R == C.guardedNorm L

def twoLevelX : Mat ℤ (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  fun p => (p.1.1.val : ℤ) - (p.2.2.val : ℤ) - 2
def twoLevelY : Mat ℤ (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  fun p => 3*(p.1.2.val : ℤ) - (p.2.1.val : ℤ) + 1

def fractionalBrick : Brick := ⟨2,2,2,7,fractional⟩

def stackCoordinate : Rows [fractionalBrick,fractionalBrick] :=
  ((0 : Fin 2),((0 : Fin 2),(0 : Fin 1)))

def checkStack : Bool :=
  runStack [fractionalBrick,fractionalBrick] (fun _ => 2) (fun _ => -3)
    (stackCoordinate,stackCoordinate) == -24

def wrong : Witness ℤ (Fin 2) (Fin 2) (Fin 2) (Fin 7) :=
  { strassen with left := fun _ _ => 0 }

def checks : List (String × Bool) :=
  [("signed Strassen entries",decide (∀ i j : Fin 2, strassen.run X Y (i,j) = mm X Y (i,j))),
   ("zero padding and crop with unequal matrix shapes",unevenPlan.runInteger smallLeft smallRight (0,0) == -11),
   ("discarded outer padding zero",pad smallEmbed (Function.Embedding.refl _) smallLeft (1,1) == 0),
   ("wrong crop differs from the actual result",
     decide (qStrassen.run (pad smallEmbed (Function.Embedding.refl _) (fun p => (smallLeft p : ℚ)))
       (pad (Function.Embedding.refl _) smallEmbed (fun p => (smallRight p : ℚ))) (1,1) ≠ -11)),
   ("invalid witness coefficient",!wrong.check && strassen.check),
   ("denominator clearing with a nonunit scale",decide (1 < scale fractional) &&
      decide (∀ i j : Fin 2, clearedRun fractional X Y (i,j) = mm X Y (i,j) ∧
        (clearedWitness fractional).run X Y (i,j) % scale fractional = 0)),
   ("two-level recursion and flat tensor witness",decide (∀ (i j k l : Fin 2),
      blockLayer strassen strassen.run twoLevelX twoLevelY ((i,j),(k,l)) =
        (strassen.tensor strassen).run twoLevelX twoLevelY ((i,j),(k,l)) ∧
      (strassen.tensor strassen).run twoLevelX twoLevelY ((i,j),(k,l)) =
        mm twoLevelX twoLevelY ((i,j),(k,l)))),
   ("accelerated guarded norm agrees on signed-capable kernel with empty regions",normCheck 6 1 (some 16)),
   ("accelerated cutoff propagates",normCheck 6 0 none),
   ("actual recursive denominator-cleared stack",checkStack)]

#eval do
  for (name, ok) in checks do
    unless ok do throw (IO.userError s!"Failed: {name}")
    IO.println s!"PASS {name}"
  IO.println s!"All {checks.length} executable rank-witness checks matched."

end Rectangular.Examples
