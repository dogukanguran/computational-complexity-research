import Rectangular.Geometry

set_option warningAsError true

namespace Rectangular

inductive Corner where
  | v0 | v1 | v2 | v3 | v4 | v5
  deriving DecidableEq

noncomputable def vertex : Corner → Shape
  | .v0 => ⟨1/6,1/6,1/6,1/2⟩
  | .v1 => ⟨1/6,1/6,1/2,1/6⟩
  | .v2 => ⟨1/4,1/4,1/4,1/4⟩
  | .v3 => ⟨1/3,0,0,2/3⟩
  | .v4 => ⟨1/3,0,1/3,1/3⟩
  | .v5 => ⟨1/2,0,0,1/2⟩

structure Weights where
  v0 : ℝ
  v1 : ℝ
  v2 : ℝ
  v3 : ℝ
  v4 : ℝ
  v5 : ℝ

def Weights.atCorner (w : Weights) : Corner → ℝ
  | .v0 => w.v0 | .v1 => w.v1 | .v2 => w.v2
  | .v3 => w.v3 | .v4 => w.v4 | .v5 => w.v5

def Weights.total (w : Weights) := w.v0+w.v1+w.v2+w.v3+w.v4+w.v5

def Weights.Valid (w : Weights) : Prop :=
  (∀ i, 0 ≤ w.atCorner i) ∧ w.total = 1

noncomputable def Weights.average (w : Weights) (f : Shape → ℝ) : ℝ :=
  w.v0*f (vertex .v0)+w.v1*f (vertex .v1)+w.v2*f (vertex .v2)+
    w.v3*f (vertex .v3)+w.v4*f (vertex .v4)+w.v5*f (vertex .v5)

noncomputable def Weights.mix (w : Weights) : Shape :=
  ⟨w.average Shape.a,w.average Shape.b,w.average Shape.e,w.average Shape.c⟩

theorem shape_eq {s t : Shape} (ha : s.a = t.a) (hb : s.b = t.b)
    (he : s.e = t.e) (hc : s.c = t.c) : s=t := by
  cases s
  cases t
  simp_all

theorem normalized_intervals (r b e : ℝ) :
    (⟨r-b,b,e,1-r-e⟩ : Shape).Oriented 1 ↔
      (1/3 ≤ r ∧ r ≤ 1/2 ∧ 0 ≤ b ∧ b ≤ r/2 ∧ b ≤ e ∧ e ≤ b+(1-2*r)) := by
  constructor
  · intro h
    have hi := Shape.r_interval h
    have ha := h.ba
    have hc := h.ac
    have he := h.be
    have hb := h.balanced.b_nonneg
    change 1/3 ≤ (r-b)+b ∧ (r-b)+b ≤ 1/2 at hi
    change b ≤ r-b at ha
    change r-b ≤ 1-r-e at hc
    change b ≤ e at he
    change 0 ≤ b at hb
    refine ⟨?_,?_,hb,?_,he,?_⟩ <;> linarith [hi.1,hi.2]
  · rintro ⟨hr,hr',hb,hbr,hbe,hee⟩
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
      simp only [Shape.total] <;> linarith

theorem mix_feasible (w : Weights) (h : w.Valid) : w.mix.Oriented 1 := by
  have h0 := h.1 .v0
  have h1 := h.1 .v1
  have h2 := h.1 .v2
  have h3 := h.1 .v3
  have h4 := h.1 .v4
  have h5 := h.1 .v5
  have hs := h.2
  simp only [Weights.atCorner, Weights.total] at *
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    norm_num [Weights.mix, Weights.average, Shape.total, vertex] <;> linarith

theorem hull_forward {s : Shape} (h : s.Oriented 1) :
    ∃ w : Weights, w.Valid ∧ w.mix = s := by
  let r := s.r
  have ha : s.a = r-s.b := by unfold r Shape.r; ring
  have hc : s.c = 1-r-s.e := by
    have ht := h.balanced.total
    unfold r Shape.r Shape.total at *
    linarith
  have repr : (⟨r-s.b,s.b,s.e,1-r-s.e⟩ : Shape) = s :=
    shape_eq ha.symm rfl rfl hc.symm
  have hi := (normalized_intervals r s.b s.e).mp (repr.symm ▸ h)
  obtain ⟨hr,hr',hb,hbr,hbe,hee⟩ := hi
  let t := 2*s.b/r
  let u := if r = 1/2 then 0 else (s.e-s.b)/(1-2*r)
  let ρ := 6*r-2
  have tr : 0 < r := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) tr.le
  have ht1 : t ≤ 1 := (div_le_iff₀ tr).mpr (by linarith)
  have ht : t*r = 2*s.b := div_mul_cancel₀ _ (ne_of_gt tr)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ ≤ 1 := by dsimp [ρ]; linarith
  have hu : 0 ≤ u ∧ u ≤ 1 ∧ u*(1-2*r) = s.e-s.b := by
    by_cases hr2 : r = 1/2
    · simp only [u,if_pos hr2]
      refine ⟨le_rfl,by norm_num,?_⟩
      linarith
    · have hh : 0 < 1-2*r := by
        have := lt_of_le_of_ne hr' hr2
        linarith
      simp only [u,if_neg hr2]
      exact ⟨div_nonneg (sub_nonneg.mpr hbe) hh.le,
        (div_le_iff₀ hh).mpr (by linarith), div_mul_cancel₀ _ (ne_of_gt hh)⟩
  let w : Weights := ⟨(1-ρ)*t*(1-u),(1-ρ)*t*u,ρ*t,
    (1-ρ)*(1-t)*(1-u),(1-ρ)*(1-t)*u,ρ*(1-t)⟩
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro v
    have hρ := sub_nonneg.mpr hρ1
    have htn := sub_nonneg.mpr ht1
    have hun := sub_nonneg.mpr hu.2.1
    cases v <;> change 0 ≤ w.atCorner _ <;> dsimp [w,Weights.atCorner]
    · exact mul_nonneg (mul_nonneg hρ ht0) hun
    · exact mul_nonneg (mul_nonneg hρ ht0) hu.1
    · exact mul_nonneg hρ0 ht0
    · exact mul_nonneg (mul_nonneg hρ htn) hun
    · exact mul_nonneg (mul_nonneg hρ htn) hu.1
    · exact mul_nonneg hρ0 htn
  · show w.total = 1
    dsimp [Weights.total,w]
    ring
  · have htb : t*r/2 = s.b := by linarith [ht]
    have hue : t*r/2 + u*(1-2*r) = s.e := by linarith [hu.2.2]
    apply shape_eq
    · calc
        w.mix.a = r-t*r/2 := by dsimp [w,Weights.mix,Weights.average,vertex,ρ]; ring
        _ = s.a := by linarith [ha,htb]
    · calc
        w.mix.b = t*r/2 := by dsimp [w,Weights.mix,Weights.average,vertex,ρ]; ring
        _ = s.b := htb
    · calc
        w.mix.e = t*r/2+u*(1-2*r) := by dsimp [w,Weights.mix,Weights.average,vertex,ρ]; ring
        _ = s.e := hue
    · calc
        w.mix.c = 1-r-t*r/2-u*(1-2*r) := by dsimp [w,Weights.mix,Weights.average,vertex,ρ]; ring
        _ = s.c := by linarith [hc,hue]

theorem exact_hull (s : Shape) : s.Oriented 1 ↔ ∃ w : Weights, w.Valid ∧ w.mix = s :=
  ⟨hull_forward, fun ⟨w,h,hs⟩ => hs ▸ mix_feasible w h⟩

theorem vertex_feasible (v : Corner) : (vertex v).Oriented 1 := by
  cases v <;> refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    norm_num [vertex,Shape.total]

theorem vertex_extreme (v : Corner) (w : Weights) (h : w.Valid) (he : w.mix = vertex v) :
    w.atCorner v = 1 := by
  have h0 := h.1 .v0
  have h1 := h.1 .v1
  have h2 := h.1 .v2
  have h3 := h.1 .v3
  have h4 := h.1 .v4
  have h5 := h.1 .v5
  have hs := h.2
  have ha := congrArg Shape.a he
  have hb := congrArg Shape.b he
  have hc := congrArg Shape.c he
  have hd := congrArg Shape.e he
  cases v <;> norm_num [vertex,Weights.mix,Weights.average,Weights.atCorner,Weights.total] at * <;> linarith

noncomputable def vertexEnvelope : Corner → ℝ
  | .v0 => 49/72 | .v1 => 49/72 | .v2 => 9/16
  | .v3 => 2/3 | .v4 => 2/3 | .v5 => 1/2

theorem vertex_values (v : Corner) :
    U (vertex v).c (vertex v).e (vertex v).b = vertexEnvelope v := by
  cases v <;> norm_num [vertex, vertexEnvelope, U]

theorem vertex_bound (v : Corner) : vertexEnvelope v ≤ 49/72 := by
  cases v <;> norm_num [vertexEnvelope]

end Rectangular
