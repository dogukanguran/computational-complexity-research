import Rectangular.Hull

set_option warningAsError true

namespace Rectangular

def Shape.plus (s t : Shape) : Shape := ⟨s.a+t.a,s.b+t.b,s.e+t.e,s.c+t.c⟩
def Shape.scale (t : ℝ) (s : Shape) : Shape := ⟨t*s.a,t*s.b,t*s.e,t*s.c⟩
def Shape.zero : Shape := ⟨0,0,0,0⟩
def Shape.Nonnegative (s : Shape) : Prop := 0 ≤ s.a ∧ 0 ≤ s.b ∧ 0 ≤ s.e ∧ 0 ≤ s.c

theorem Shape.Balanced.nonnegative {d : ℝ} {s : Shape} (h : s.Balanced d) :
    s.Nonnegative := ⟨h.a_nonneg,h.b_nonneg,h.e_nonneg,h.c_nonneg⟩

theorem Shape.scale_nonnegative {t : ℝ} {s : Shape} (ht : 0 ≤ t)
    (hs : s.Nonnegative) : (s.scale t).Nonnegative := by
  rcases hs with ⟨ha,hb,he,hc⟩
  exact ⟨mul_nonneg ht ha,mul_nonneg ht hb,mul_nonneg ht he,mul_nonneg ht hc⟩

theorem Shape.plus_nonnegative {s t : Shape} (hs : s.Nonnegative) (ht : t.Nonnegative) :
    (s.plus t).Nonnegative := by
  rcases hs with ⟨ha,hb,he,hc⟩
  rcases ht with ⟨ta,tb,te,tc⟩
  exact ⟨add_nonneg ha ta,add_nonneg hb tb,add_nonneg he te,add_nonneg hc tc⟩

def evalExponent (ω : ℝ → ℝ → ℝ → ℝ) (s : Shape) := ω s.c s.e s.b

/-- Imported asymptotic-rank properties on the projection (c,e,b) of nonnegative shapes. -/
structure ExponentLaws (ω : ℝ → ℝ → ℝ → ℝ) : Prop where
  zero : evalExponent ω Shape.zero = 0
  homogeneous : ∀ (t : ℝ) (s : Shape), 0 ≤ t → s.Nonnegative →
    evalExponent ω (s.scale t) = t * evalExponent ω s
  subadditive : ∀ (s t : Shape), s.Nonnegative → t.Nonnegative →
    evalExponent ω (s.plus t) ≤ evalExponent ω s + evalExponent ω t

def MinEnvelope (ω : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ z → z ≤ x → z ≤ y → ω x y z ≤ U x y z

theorem analytic_implication (ω : ℝ → ℝ → ℝ → ℝ) (H : MinEnvelope ω)
    {d : ℝ} {s : Shape} (hd : 0 < d) (h : s.Oriented d) : evalExponent ω s ≤ 49*d/72 :=
  (H _ _ _ h.balanced.b_nonneg (h.ba.trans h.ac) h.be).trans (analytic_bound hd h)

private def shapeSum (xs : List Shape) : Shape := xs.foldr Shape.plus Shape.zero

private theorem shapeSum_bound (ω : ℝ → ℝ → ℝ → ℝ) (hω : ExponentLaws ω)
    (xs : List Shape) (hx : ∀ x ∈ xs, x.Nonnegative) :
    (shapeSum xs).Nonnegative ∧ evalExponent ω (shapeSum xs) ≤ (xs.map (evalExponent ω)).sum := by
  induction xs with
  | nil => exact ⟨by norm_num [shapeSum,Shape.zero,Shape.Nonnegative], hω.zero.le⟩
  | cons x xs ih =>
    have h1 := hx x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => hx y (List.mem_cons_of_mem x hy))
    exact ⟨Shape.plus_nonnegative h1 h2.1,
      (hω.subadditive _ _ h1 h2.1).trans (add_le_add_left h2.2 _)⟩

theorem weighted_interpolation (ω : ℝ → ℝ → ℝ → ℝ) (hω : ExponentLaws ω)
    (w : Weights) (hw : w.Valid) : evalExponent ω w.mix ≤ w.average (evalExponent ω) := by
  let X := [ (vertex .v0).scale w.v0, (vertex .v1).scale w.v1, (vertex .v2).scale w.v2,
    (vertex .v3).scale w.v3, (vertex .v4).scale w.v4, (vertex .v5).scale w.v5 ]
  have hn (v : Corner) := (vertex_feasible v).balanced.nonnegative
  have hx : ∀ x ∈ X, x.Nonnegative := by
    intro x hx
    simp [X] at hx
    rcases hx with h|h|h|h|h|h
    · exact h ▸ Shape.scale_nonnegative (hw.1 .v0) (hn .v0)
    · exact h ▸ Shape.scale_nonnegative (hw.1 .v1) (hn .v1)
    · exact h ▸ Shape.scale_nonnegative (hw.1 .v2) (hn .v2)
    · exact h ▸ Shape.scale_nonnegative (hw.1 .v3) (hn .v3)
    · exact h ▸ Shape.scale_nonnegative (hw.1 .v4) (hn .v4)
    · exact h ▸ Shape.scale_nonnegative (hw.1 .v5) (hn .v5)
  have hs : shapeSum X = w.mix := by
    apply shape_eq <;>
      simp [X,shapeSum,Shape.plus,Shape.scale,Shape.zero,Weights.mix,Weights.average] <;> ring
  have H := (shapeSum_bound ω hω X hx).2
  rw [hs] at H
  simp only [X,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at H
  have e0 := hω.homogeneous _ _ (hw.1 .v0) (hn .v0)
  have e1 := hω.homogeneous _ _ (hw.1 .v1) (hn .v1)
  have e2 := hω.homogeneous _ _ (hw.1 .v2) (hn .v2)
  have e3 := hω.homogeneous _ _ (hw.1 .v3) (hn .v3)
  have e4 := hω.homogeneous _ _ (hw.1 .v4) (hn .v4)
  have e5 := hω.homogeneous _ _ (hw.1 .v5) (hn .v5)
  simp only [Weights.atCorner] at e0 e1 e2 e3 e4 e5
  rw [e0,e1,e2,e3,e4,e5] at H
  unfold Weights.average
  linarith

theorem vertex_implication_normalized (ω : ℝ → ℝ → ℝ → ℝ) (hω : ExponentLaws ω)
    (H : MinEnvelope ω) {s : Shape} (hs : s.Oriented 1) : evalExponent ω s ≤ 49/72 := by
  obtain ⟨w,hw,rfl⟩ := hull_forward hs
  have vbound (v : Corner) : evalExponent ω (vertex v) ≤ 49/72 := by
    have h := vertex_feasible v
    have hv := (H _ _ _ h.balanced.b_nonneg (h.ba.trans h.ac) h.be)
    unfold evalExponent
    exact hv.trans ((vertex_values v).trans_le (vertex_bound v))
  have h0 := mul_le_mul_of_nonneg_left (vbound .v0) (hw.1 .v0)
  have h1 := mul_le_mul_of_nonneg_left (vbound .v1) (hw.1 .v1)
  have h2 := mul_le_mul_of_nonneg_left (vbound .v2) (hw.1 .v2)
  have h3 := mul_le_mul_of_nonneg_left (vbound .v3) (hw.1 .v3)
  have h4 := mul_le_mul_of_nonneg_left (vbound .v4) (hw.1 .v4)
  have h5 := mul_le_mul_of_nonneg_left (vbound .v5) (hw.1 .v5)
  have hsum := hw.2
  simp only [Weights.total,Weights.atCorner] at *
  apply (weighted_interpolation ω hω w hw).trans
  unfold Weights.average
  linarith

theorem normalize {d : ℝ} {s : Shape} (hd : 0 < d) (hs : s.Oriented d) :
    (s.scale d⁻¹).Oriented 1 := by
  have hd0 : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  have hmul : d⁻¹*d = 1 := inv_mul_cancel₀ (ne_of_gt hd)
  rcases hs with ⟨⟨ha,hb,he,hc,ht,hlo,hhi,hlo',hhi'⟩,hba,hac,hbe⟩
  unfold Shape.total at ht
  have hh (x y : ℝ) (h : x ≤ y) := mul_le_mul_of_nonneg_left h hd0
  refine ⟨⟨mul_nonneg hd0 ha,mul_nonneg hd0 hb,mul_nonneg hd0 he,mul_nonneg hd0 hc,
    ?_,?_,?_,?_,?_⟩,hh _ _ hba,hh _ _ hac,hh _ _ hbe⟩ <;> dsimp [Shape.scale,Shape.total]
  · rw [← mul_add,← mul_add,← mul_add,ht,hmul]
  · linarith only [hh _ _ hlo,hmul]
  · linarith only [hh _ _ hhi,hmul]
  · linarith only [hh _ _ hlo',hmul]
  · linarith only [hh _ _ hhi',hmul]

theorem vertex_implication (ω : ℝ → ℝ → ℝ → ℝ) (hω : ExponentLaws ω) (H : MinEnvelope ω)
    {d : ℝ} {s : Shape} (hd : 0 < d) (hs : s.Oriented d) : evalExponent ω s ≤ 49*d/72 := by
  have hn := normalize hd hs
  have h := vertex_implication_normalized ω hω H hn
  have hd' : d*d⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hd)
  have he : (s.scale d⁻¹).scale d = s := by
    apply shape_eq <;> dsimp [Shape.scale] <;> rw [← mul_assoc,hd',one_mul]
  rw [← he, hω.homogeneous _ _ hd.le hn.balanced.nonnegative]
  have h0 := mul_le_mul_of_nonneg_left h hd.le
  linarith

end Rectangular
