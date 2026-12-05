import ExactNorm.Guarded

set_option warningAsError true
open scoped BigOperators

namespace ExactNorm
variable {d : ℕ} {w : Width d} {ι : Type} [Fintype ι]

/-- A compiler must independently justify this semantic relation for each returned circuit. -/
structure Representation (e : ι ≃ fullCoord w) (v : BooleanVerification.Vector ι) where
  size : ℕ
  circuit : Circuit w size
  correct : ∀ x, circuit.outputCoeff (e x) = v x

def representedKernel (e : ι ≃ fullCoord w)
    (compile : (v : BooleanVerification.Vector ι) → Option (Representation e v)) (L : ℕ) :
    BooleanVerification.NormKernel ι :=
  fun v => do
    let rep ← compile v
    rep.circuit.guardedNorm L

theorem represented_exact (hd : 2 ≤ d) (e : ι ≃ fullCoord w)
    (compile : (v : BooleanVerification.Vector ι) → Option (Representation e v)) (L : ℕ) :
    (representedKernel e compile L).Exact := by
  intro v z h
  cases hrep : compile v with
  | none => simp [representedKernel,hrep] at h
  | some rep =>
    have hr : rep.circuit.guardedNorm L = some z := by simpa [representedKernel,hrep] using h
    refine (rep.circuit.guarded_exact hd L z hr).trans ?_
    unfold BooleanVerification.Vector.norm BooleanVerification.Vector.dot Task008.dot
    exact Fintype.sum_equiv e.symm _ _ (fun y => by
      have hxy := rep.correct (e.symm y)
      rw [e.apply_symm_apply] at hxy
      rw [hxy])

theorem represented_verifier_refinement {n g : ℕ}
    (hd : 2 ≤ d) (e : ι ≃ fullCoord w)
    (compile : (v : BooleanVerification.Vector ι) → Option (Representation e v)) (L : ℕ)
    (C : BooleanVerification.Circuit n g) (layout : BooleanVerification.Layout n ι)
    (W : BooleanVerification.Certificate g ι) (zeroOutput : Bool)
    (h : BooleanVerification.verifyWith (representedKernel e compile L) C layout W zeroOutput = some ()) :
    (if zeroOutput then BooleanVerification.acceptsZero C layout W else BooleanVerification.accepts C layout W) = true :=
  BooleanVerification.verifier_refinement _ (represented_exact hd e compile L) C layout W zeroOutput h

end ExactNorm
