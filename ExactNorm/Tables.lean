import ExactNorm.Schoolbook

set_option warningAsError true
open scoped BigOperators

namespace ExactNorm

def tabulate {α : Type} [Fintype α] (f : α → ℤ) : Finset (α × ℤ) :=
  Finset.univ.map ⟨fun x => (x, f x), fun _ _ h => congrArg Prod.fst h⟩

def tableLookup {α : Type} [DecidableEq α] (rows : Finset (α × ℤ)) (x : α) : ℤ :=
  ∑ r ∈ rows, if r.1 = x then r.2 else 0

theorem lookup_tabulate {α : Type} [Fintype α] [DecidableEq α] (f : α → ℤ) (x : α) :
    tableLookup (tabulate f) x = f x := by
  unfold tableLookup tabulate
  rw [Finset.sum_map]
  simp

theorem tabulate_count {α : Type} [Fintype α] (f : α → ℤ) :
    (tabulate f).card = Fintype.card α := by simp [tabulate]

def Term.store {d : ℕ} {w : Width d} (p : Term w) : Term w :=
  let ls := tabulate p.left
  let rs := tabulate p.right
  ⟨p.cut, tableLookup ls, tableLookup rs⟩

theorem Term.store_eq {d : ℕ} {w : Width d} (p : Term w) : p.store = p := by
  cases p with
  | mk S l r =>
    have hl : tableLookup (tabulate l) = l := funext (lookup_tabulate l)
    have hr : tableLookup (tabulate r) = r := funext (lookup_tabulate r)
    simp [Term.store, hl, hr]

namespace Circuit
variable {d s : ℕ} {w : Width d} (C : Circuit w s)

/-- Store both factors once per marker before running the ordered pair contractions. -/
def storedSchoolbook : ℤ :=
  let rows := (Finset.univ : Finset C.Marker).map
    ⟨fun γ => (γ, (C.factors γ).store), fun _ _ h => congrArg Prod.fst h⟩
  ∑ u ∈ rows, ∑ v ∈ rows, pair u.2 v.2

theorem stored_eq : C.storedSchoolbook = C.schoolbook := by
  unfold storedSchoolbook schoolbook
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Term.store_eq]

end Circuit
end ExactNorm
