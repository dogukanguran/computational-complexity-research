import BooleanVerification.Semantic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fin.Tuple.Basic

set_option warningAsError true
open scoped BigOperators

namespace BooleanVerification

variable {n g : ℕ}

def satisfying (C : Circuit n g) : Finset (Assignment n) :=
  Finset.univ.filter fun x => C.result x = true

def count (C : Circuit n g) : ℕ := (satisfying C).card

def Unsatisfiable (C : Circuit n g) : Prop := ∀ x : Assignment n, C.result x = false

theorem unsat_correct (C : Circuit n g) :
    (∃ W : Certificate g (Assignment n), acceptsZero C Layout.dense W = true) ↔ Unsatisfiable C := by
  constructor
  · rintro ⟨W, h⟩ x
    obtain ⟨hg, hz⟩ := (acceptsZero_iff C Layout.dense W).mp h
    have hx := congrFun ((soundness C Layout.dense W hg C.output).symm.trans hz) x
    cases he : C.result x <;> simp_all [truth, Layout.lift, Layout.dense, Circuit.result]
  · intro h
    refine ⟨truth C Layout.dense, (acceptsZero_iff C Layout.dense _).mpr ⟨completeness C _, ?_⟩⟩
    funext x
    change bit (C.result x) = 0
    rw [h x, bit_false]

theorem truth_mass (C : Circuit n g) :
    Vector.mass Layout.dense.genuine (truth C Layout.dense C.output) = (count C : ℤ) := by
  unfold Vector.mass Vector.dot Task008.dot count satisfying
  simp only [Layout.dense, Layout.genuine, Option.isSome, bit_true, mul_one, truth, Layout.lift]
  change (∑ x : Assignment n, (if C.result x = true then (1 : ℤ) else 0)) =
    ((Finset.univ.filter fun x => C.result x = true).card : ℤ)
  rw [← Finset.sum_filter]
  simp

theorem exact_count (C : Circuit n g) (W : Certificate g (Assignment n))
    (h : accepts C Layout.dense W = true) :
    Vector.mass Layout.dense.genuine (W C.output) = (count C : ℤ) := by
  rw [soundness C Layout.dense W h C.output, truth_mass]

theorem unique_count (C : Circuit n g) (W V : Certificate g (Assignment n))
    (hW : accepts C Layout.dense W = true) (hV : accepts C Layout.dense V = true) :
    Vector.mass Layout.dense.genuine (W C.output) =
      Vector.mass Layout.dense.genuine (V C.output) :=
  (exact_count C W hW).trans (exact_count C V hV).symm

def countTest (C : Circuit n g) (L : Layout n (Assignment n))
    (W : Certificate g (Assignment n)) (claimed : ℤ) : Test (Assignment n) :=
  [(massRequest L (W C.output), .literal claimed)]

def acceptsCount (C : Circuit n g) (W : Certificate g (Assignment n)) (claimed : ℤ) : Bool :=
  (gateTests C Layout.dense W ++ countTest C Layout.dense W claimed).passes

theorem supplied_count_correct (C : Circuit n g) (claimed : ℤ) :
    (∃ W : Certificate g (Assignment n), acceptsCount C W claimed = true) ↔ claimed = (count C : ℤ) := by
  have split (W : Certificate g (Assignment n)) :
      acceptsCount C W claimed = true ↔ accepts C Layout.dense W = true ∧
        Vector.mass Layout.dense.genuine (W C.output) = claimed := by
    have hMass :
        (massRequest (Layout.dense : Layout n (Assignment n)) (W C.output)).value =
          Vector.mass Layout.dense.genuine (W C.output) := rfl
    simp only [acceptsCount, accepts, countTest, Test.passes, List.all_append, Bool.and_eq_true,
      List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, Scalar.value, hMass]
  constructor
  · rintro ⟨W, h⟩
    obtain ⟨ha, hm⟩ := (split W).mp h
    exact hm.symm.trans (exact_count C W ha)
  · intro h
    exact ⟨truth C Layout.dense, (split _).mpr ⟨completeness C _, (truth_mass C).trans h.symm⟩⟩

theorem assignment_card (n : ℕ) : Fintype.card (Assignment n) = 2 ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, Fintype.card_eq_one_iff]
    exact ⟨fun _ => false, fun x => funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
    let s := (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Assignment n))
    have all : s.map e.toEmbedding = (Finset.univ : Finset (Assignment (n + 1))) := by
      ext x
      exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_map.mpr ⟨e.symm x, by simp [s], e.apply_symm_apply x⟩⟩
    rw [← Finset.card_univ, ← all, Finset.card_map, Finset.card_product, Finset.card_univ,
      Finset.card_univ, Fintype.card_bool, ih, pow_succ, mul_comm]

theorem count_upper (C : Circuit n g) : count C ≤ 2 ^ n := by
  rw [← assignment_card n, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem count_zero (C : Circuit n g) : count C = 0 ↔ Unsatisfiable C := by
  simp [count, satisfying, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Unsatisfiable]

theorem count_full (C : Circuit n g) :
    count C = 2 ^ n ↔ ∀ x : Assignment n, C.result x = true := by
  rw [← assignment_card n, count, Finset.card_eq_iff_eq_univ]
  simp [satisfying, Finset.eq_univ_iff_forall]

end BooleanVerification
