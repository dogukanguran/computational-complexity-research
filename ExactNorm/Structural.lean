import ExactNorm.Guarded

set_option warningAsError true
open scoped BigOperators

namespace ExactNorm

theorem coord_empty {d : ℕ} (w : Width d) : Fintype.card (Coord w ∅) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨fun j => (Finset.not_mem_empty _ j.property).elim, ?_⟩
  intro x
  funext j
  exact (Finset.not_mem_empty _ j.property).elim

theorem empty_group_norm_zero {d s : ℕ} {w : Width d} (C : Circuit w s)
    (j : Group d) (hj : w j = 0) : BooleanVerification.Vector.norm C.outputCoeff = 0 := by
  have absent (x : fullCoord w) : False :=
    Fin.elim0 (hj ▸ x ⟨j, Finset.mem_univ _⟩)
  unfold BooleanVerification.Vector.norm BooleanVerification.Vector.dot Task008.dot
  apply Finset.sum_eq_zero
  intro x _
  exact (absent x).elim

theorem coord_singleton {d : ℕ} (w : Width d) (j : Group d) :
    Fintype.card (Coord w {j}) = w j := by
  let e : Coord w {j} ≃ Fin (w j) := {
    toFun := fun x => x ⟨j, Finset.mem_singleton_self _⟩
    invFun := fun x a => (Finset.mem_singleton.mp a.property).symm ▸ x
    left_inv := by
      intro x
      funext ⟨i,hi⟩
      have h : i = j := Finset.mem_singleton.mp hi
      subst i
      rfl
    right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem coord_bound {d : ℕ} (w : Width d) (m : ℕ) (hw : ∀ j, w j ≤ m)
    (S : Shape d) : Fintype.card (Coord w S) ≤ m^S.card := by
  induction S using Finset.induction_on with
  | empty => rw [coord_empty]; simp
  | @insert a S ha ih =>
    have p : Split (insert a S) {a} S := by
      refine ⟨?_, Finset.subset_insert _ _, ?_, ?_⟩
      · intro j hj
        have he : j = a := Finset.mem_singleton.mp hj
        subst j
        exact Finset.mem_insert_self _ _
      · intro j hj
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hj
      · simp [ha]
    rw [p.card_join, coord_singleton, Finset.card_insert_of_not_mem ha, pow_succ,
      Nat.mul_comm (m^S.card) m]
    exact Nat.mul_le_mul (hw a) ih

def tripleCounts {d : ℕ} {w : Width d} (p q : Term w) : ℕ × ℕ :=
  let A := Fintype.card (Coord w (Regions.a p.cut q.cut))
  let B := Fintype.card (Coord w (Regions.b p.cut q.cut))
  let C := Fintype.card (Coord w (Regions.c p.cut q.cut))
  let D := Fintype.card (Coord w (Regions.e p.cut q.cut))
  let k := (d+5)/6
  if k ≤ (Regions.b p.cut q.cut).card ∧ k ≤ (Regions.c p.cut q.cut).card then
    (A*D*B, A*D*C)
  else (B*C*A, B*C*D)

theorem triple_counts_bound {d : ℕ} {w : Width d} (p q : Term w) (hd : 2 ≤ d)
    (hp : Circuit.Balanced p.cut) (hq : Circuit.Balanced q.cut)
    (m : ℕ) (hm : 1 ≤ m) (hw : ∀ j, w j ≤ m) :
    (tripleCounts p q).1 ≤ m^(d-(d+5)/6) ∧
    (tripleCounts p q).2 ≤ m^(d-(d+5)/6) := by
  have hab := Regions.card_split (Regions.ab p.cut q.cut)
  have hcd := Regions.card_split (Regions.ce p.cut q.cut)
  have ht := Finset.card_add_card_compl p.cut
  rw [Fintype.card_fin] at ht
  have h := Regions.eligible p.cut q.cut hd hp hq
  dsimp only at h
  have helper (A B D : Shape d) (hs : A.card+B.card+D.card ≤ d-(d+5)/6) :
      Fintype.card (Coord w A) * Fintype.card (Coord w B) * Fintype.card (Coord w D) ≤
        m^(d-(d+5)/6) := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (coord_bound w m hw A) (coord_bound w m hw B))
      (coord_bound w m hw D)).trans
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) hs
  unfold tripleCounts
  dsimp only
  split
  next he =>
    exact ⟨helper _ _ _ (by omega), helper _ _ _ (by omega)⟩
  next he =>
    have hout := h.resolve_right he
    exact ⟨helper _ _ _ (by omega), helper _ _ _ (by omega)⟩

namespace Circuit
variable {d s : ℕ} {w : Width d} (C : Circuit w s)

theorem light_cells (m : ℕ) (hm : 1 ≤ m) (hw : ∀ j, w j ≤ m)
    (i : Fin s) (h : C.Light i) :
    Fintype.card (Coord w (C.shape i)) ≤ m^(2*d/3) := by
  apply (coord_bound w m hw _).trans
  unfold Light at h
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem quotient_cells (m : ℕ) (hm : 1 ≤ m) (hw : ∀ j, w j ≤ m)
    (γ : C.Marker) (i : Fin s) (h : C.shape γ.val ⊆ C.shape i) :
    Fintype.card (Coord w (C.shape i \ C.shape γ.val)) ≤ m^(2*d/3) := by
  have hs := C.quotient_width γ i h
  exact (coord_bound w m hw _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem factor_cells (m : ℕ) (hm : 1 ≤ m) (hw : ∀ j, w j ≤ m) (γ : C.Marker) :
    Fintype.card (Coord w (C.factors γ).cut) ≤ m^(2*d/3) ∧
    Fintype.card (Coord w ((C.factors γ).cutᶜ)) ≤ m^(2*d/3) := by
  obtain ⟨_,hl,_,hr⟩ := C.factors_balanced γ
  exact ⟨(coord_bound w m hw _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    (coord_bound w m hw _).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem light_labels_bound : Fintype.card {i // C.Light i} ≤ s :=
  (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin s)

theorem quotient_labels_bound : s * Fintype.card C.Marker ≤ s*s :=
  Nat.mul_le_mul_left _ C.marker_count

theorem ordered_pairs_bound : Fintype.card C.Marker * Fintype.card C.Marker ≤ s*s :=
  Nat.mul_le_mul C.marker_count C.marker_count

end Circuit
end ExactNorm
