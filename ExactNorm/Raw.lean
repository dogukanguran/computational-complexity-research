import ExactNorm.Guarded

set_option warningAsError true

namespace ExactNorm

inductive Raw {d : ℕ} (w : Width d) where
  | zero
  | scalar (z : ℤ)
  | var (j : Group d) (a : Fin (w j))
  | add (l r : ℕ)
  | mul (l r : ℕ)

def Raw.lower {d : ℕ} {w : Width d} (k : ℕ) : Raw w → Option (Instr w k)
  | .zero => some .zero
  | .scalar z => some (.scalar z)
  | .var j a => some (.var j a)
  | .add l r => if hl : l < k then if hr : r < k then some (.add ⟨l,hl⟩ ⟨r,hr⟩) else none else none
  | .mul l r => if hl : l < k then if hr : r < k then some (.mul ⟨l,hl⟩ ⟨r,hr⟩) else none else none

def typedAt {d s : ℕ} {w : Width d} (sh : Fin s → Shape d) (i : Fin s) :
    Instr w i.val → Prop
  | .zero => True
  | .scalar _ => sh i = ∅
  | .var j _ => sh i = {j}
  | .add l r => sh (before i l) = sh i ∧ sh (before i r) = sh i
  | .mul l r => sh (before i l) ∪ sh (before i r) = sh i ∧
      Disjoint (sh (before i l)) (sh (before i r))

instance {d s : ℕ} {w : Width d} (sh : Fin s → Shape d) (i : Fin s) (c : Instr w i.val) :
    Decidable (typedAt sh i c) := by unfold typedAt; split <;> infer_instance

/-- Validate explicit gate rows. The variable position and group were already decoded. -/
def validate {d : ℕ} {w : Width d} (rows : Array (Shape d × Raw w)) (out : ℕ) :
    Option (Circuit w rows.size) := do
  if ho : out < rows.size then
    let sh (i : Fin rows.size) := (rows[i.val]).1
    let partialCode (i : Fin rows.size) := (rows[i.val]).2.lower i.val
    if codes : ∀ i, (partialCode i).isSome then
      let code := fun i => (partialCode i).get (codes i)
      if ht : ∀ i, typedAt sh i (code i) then
        if hf : sh ⟨out,ho⟩ = Finset.univ then
          some ⟨sh,code,fun i => by
            have hi := ht i
            cases he : code i <;> simp only [typedAt, he] at hi ⊢ <;> assumption,⟨out,ho⟩,hf⟩
        else none
      else none
    else none
  else none

end ExactNorm
