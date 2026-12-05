import ResearchSupport.GeometryBounds

set_option warningAsError true

namespace Rectangular

structure Shape where
  a : ℝ
  b : ℝ
  e : ℝ
  c : ℝ

def Shape.r (s : Shape) : ℝ := s.a + s.b

def Shape.total (s : Shape) : ℝ := s.a + s.b + s.e + s.c

structure Shape.Balanced (d : ℝ) (s : Shape) : Prop where
  a_nonneg : 0 ≤ s.a
  b_nonneg : 0 ≤ s.b
  e_nonneg : 0 ≤ s.e
  c_nonneg : 0 ≤ s.c
  total : s.total = d
  ab_lower : d/3 ≤ s.a+s.b
  ab_upper : s.a+s.b ≤ 2*d/3
  ae_lower : d/3 ≤ s.a+s.e
  ae_upper : s.a+s.e ≤ 2*d/3

structure Shape.Oriented (d : ℝ) (s : Shape) : Prop where
  balanced : s.Balanced d
  ba : s.b ≤ s.a
  ac : s.a ≤ s.c
  be : s.b ≤ s.e

def Shape.flipFirst (s : Shape) : Shape := ⟨s.e,s.c,s.a,s.b⟩
def Shape.flipSecond (s : Shape) : Shape := ⟨s.b,s.a,s.c,s.e⟩
def Shape.exchange (s : Shape) : Shape := ⟨s.a,s.e,s.b,s.c⟩
def Shape.turn (s : Shape) : Shape := ⟨s.c,s.b,s.e,s.a⟩

theorem Shape.turn_legal (s : Shape) :
    s.turn = s.flipFirst.flipSecond.exchange := by cases s; rfl

theorem Shape.flipFirst_balanced {d : ℝ} {s : Shape} (h : s.Balanced d) :
    s.flipFirst.Balanced d := by
  rcases h with ⟨ha,hb,he,hc,ht,hl,hu,hl',hu'⟩
  unfold Shape.total at ht
  constructor <;> simp [Shape.flipFirst, Shape.total] <;> linarith

theorem Shape.flipSecond_balanced {d : ℝ} {s : Shape} (h : s.Balanced d) :
    s.flipSecond.Balanced d := by
  rcases h with ⟨ha,hb,he,hc,ht,hl,hu,hl',hu'⟩
  unfold Shape.total at ht
  constructor <;> simp [Shape.flipSecond, Shape.total] <;> linarith

theorem Shape.exchange_balanced {d : ℝ} {s : Shape} (h : s.Balanced d) :
    s.exchange.Balanced d := by
  rcases h with ⟨ha,hb,he,hc,ht,hl,hu,hl',hu'⟩
  unfold Shape.total at ht
  constructor <;> simp [Shape.exchange, Shape.total] <;> linarith

noncomputable def Shape.putMinimum (s : Shape) : Shape :=
  if s.b ≤ s.a ∧ s.b ≤ s.e ∧ s.b ≤ s.c then s
  else if s.a ≤ s.b ∧ s.a ≤ s.e ∧ s.a ≤ s.c then s.flipSecond
  else if s.e ≤ s.a ∧ s.e ≤ s.b ∧ s.e ≤ s.c then s.exchange
  else s.flipFirst

theorem Shape.putMinimum_spec {d : ℝ} {s : Shape} (h : s.Balanced d) :
    s.putMinimum.Balanced d ∧ s.putMinimum.b ≤ s.putMinimum.a ∧
      s.putMinimum.b ≤ s.putMinimum.e ∧ s.putMinimum.b ≤ s.putMinimum.c := by
  unfold Shape.putMinimum
  split
  next hb => exact ⟨h,hb⟩
  split
  next ha =>
    exact ⟨Shape.flipSecond_balanced h,ha.1,ha.2.2,ha.2.1⟩
  split
  next he =>
    exact ⟨Shape.exchange_balanced h,he.1,he.2.1,he.2.2⟩
  next hb ha he =>
    have hc : s.c ≤ s.a ∧ s.c ≤ s.b ∧ s.c ≤ s.e := by
      by_cases hab : s.a ≤ s.b
      · by_cases hae : s.a ≤ s.e
        · have hca : s.c ≤ s.a := (lt_of_not_ge fun hc => ha ⟨hab,hae,hc⟩).le
          exact ⟨hca,hca.trans hab,hca.trans hae⟩
        · have hea : s.e ≤ s.a := (lt_of_not_ge hae).le
          have heb := hea.trans hab
          have hce : s.c ≤ s.e := (lt_of_not_ge fun hc => he ⟨hea,heb,hc⟩).le
          exact ⟨hce.trans hea,hce.trans heb,hce⟩
      · have hba : s.b ≤ s.a := (lt_of_not_ge hab).le
        by_cases hbe : s.b ≤ s.e
        · have hcb : s.c ≤ s.b := (lt_of_not_ge fun hc => hb ⟨hba,hbe,hc⟩).le
          exact ⟨hcb.trans hba,hcb,hcb.trans hbe⟩
        · have heb : s.e ≤ s.b := (lt_of_not_ge hbe).le
          have hea := heb.trans hba
          have hce : s.c ≤ s.e := (lt_of_not_ge fun hc => he ⟨hea,heb,hc⟩).le
          exact ⟨hce.trans hea,hce.trans heb,hce⟩

    exact ⟨Shape.flipFirst_balanced h,hc.2.2,hc.1,hc.2.1⟩

noncomputable def Shape.orient (s : Shape) : Shape :=
  let u := s.putMinimum
  if u.a ≤ u.c then u else u.turn

theorem Shape.orient_spec {d : ℝ} {s : Shape} (h : s.Balanced d) :
    s.orient.Oriented d := by
  obtain ⟨hb,ha,he,hc⟩ := Shape.putMinimum_spec h
  unfold Shape.orient
  dsimp only
  split
  next hcut => exact ⟨hb,ha,hcut,he⟩
  next hcut =>
    refine ⟨?_,hc,le_of_lt (lt_of_not_ge hcut),he⟩
    rw [Shape.turn_legal]
    exact Shape.exchange_balanced (Shape.flipSecond_balanced (Shape.flipFirst_balanced hb))

theorem Shape.r_interval {d : ℝ} {s : Shape} (h : s.Oriented d) : d/3 ≤ s.r ∧ s.r ≤ d/2 := by
  have ht := h.balanced.total
  unfold Shape.total at ht
  exact ⟨h.balanced.ab_lower, by unfold Shape.r; linarith [h.ac,h.be]⟩

/-- The AVZ envelope on x,y ≥ z ≥ 0. It is symmetric in x,y. -/
noncomputable def U (x y z : ℝ) : ℝ := by
  classical
  exact if z*(x+y) ≤ x*y then x+y else (x*y+x*z+y*z)^2/(4*x*y*z)

theorem U_first (x y z : ℝ) (h : z*(x+y) ≤ x*y) : U x y z = x+y := by simp [U,h]
theorem U_second (x y z : ℝ) (h : x*y < z*(x+y)) :
    U x y z = (x*y+x*z+y*z)^2/(4*x*y*z) := by simp [U,not_le.mpr h]

theorem U_symm (x y z : ℝ) : U x y z = U y x z := by
  have h1 : x+y = y+x := add_comm _ _
  have h2 : x*y = y*x := mul_comm _ _
  have h3 : x*y+x*z+y*z = y*x+y*z+x*z := by ring
  have h4 : 4*x*y*z = 4*y*x*z := by ring
  by_cases h : z*(x+y) ≤ x*y
  · rw [U_first _ _ _ h, U_first y x z (by rwa [← h1, ← h2]), h1]
  · rw [U_second _ _ _ (lt_of_not_ge h),
      U_second y x z (by rw [← h1, ← h2]; exact lt_of_not_ge h), h3, h4]

theorem U_zero (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : U x y 0 = x+y :=
  U_first _ _ _ (by simpa using mul_nonneg hx hy)

theorem excess_identity (c e b : ℝ) :
    (c*e+c*b+e*b)^2 - (c+e)*(4*c*e*b) = (b*(c+e)-c*e)^2 := by ring

theorem final_factorization (d r : ℝ) :
    (49*d/72-(d-r))*(16*(d-3*r/2))-r^2 =
      (r-d/3)*(46*d/3-25*r) := by ring

theorem denominator_positive {d : ℝ} {s : Shape} (hd : 0 < d) (h : s.Oriented d) :
    0 < d-s.r-s.b ∧ 0 < d-3*s.r/2 := by
  have hbr : 2*s.b ≤ s.r := by unfold Shape.r; linarith [h.ba]
  have hru := (Shape.r_interval h).2
  constructor <;> linarith

theorem analytic_first {d : ℝ} {s : Shape} (hd : 0 < d) (h : s.Oriented d) :
    U s.c s.e s.b ≤ d-s.r + s.b^2/(4*(d-s.r-s.b)) := by
  let S := s.c+s.e
  let p := s.c*s.e
  have hS : S = d-s.r := by
    have ht := h.balanced.total
    unfold S Shape.total Shape.r at *
    linarith
  have hb := h.balanced.b_nonneg
  have hden : 0 < S-s.b := by rw [hS]; exact (denominator_positive hd h).1
  rw [← hS]
  by_cases hbranch : s.b*S ≤ p
  · rw [U_first _ _ _ hbranch]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by linarith))
  · have hp0 : 0 ≤ p := mul_nonneg h.balanced.c_nonneg h.balanced.e_nonneg
    have hb0 : 0 < s.b := by
      by_contra! hz
      have heq : s.b = 0 := le_antisymm hz hb
      simp [heq,hp0] at hbranch
    have hp : 0 < p := mul_pos (hb0.trans_le (h.ba.trans h.ac)) (hb0.trans_le h.be)
    have hden1 : 0 < 4*s.c*s.e*s.b := mul_pos (mul_pos (mul_pos (by norm_num)
      (hb0.trans_le (h.ba.trans h.ac))) (hb0.trans_le h.be)) hb0
    have hprod : s.b*(S-s.b) ≤ p := by
      dsimp [S,p]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (h.ba.trans h.ac)) (sub_nonneg.mpr h.be)]
    have hcross := envelopeExcessCleared s.b S p hb0 (by linarith)
      hprod (le_of_lt (lt_of_not_ge hbranch))
    rw [U_second _ _ _ (lt_of_not_ge hbranch)]
    have hdecomp : (s.c*s.e+s.c*s.b+s.e*s.b)^2/(4*s.c*s.e*s.b) =
        S + (s.b*S-p)^2/(4*s.c*s.e*s.b) := by
      have hmul : S*(4*s.c*s.e*s.b)/(4*s.c*s.e*s.b) = S :=
        mul_div_cancel_right₀ _ (ne_of_gt hden1)
      calc
        _ = (S*(4*s.c*s.e*s.b)+(s.b*S-p)^2)/(4*s.c*s.e*s.b) := by
          dsimp [S,p]
          congr 1
          linarith only [excess_identity s.c s.e s.b]
        _ = _ := by rw [add_div, hmul]
    rw [hdecomp]
    apply add_le_add_left
    apply (div_le_div_iff₀ hden1 (show 0 < 4*(S-s.b) by linarith)).mpr
    calc
      _ = 4*((s.b*S-p)^2*(S-s.b)) := by ring
      _ ≤ 4*(s.b^3*p) := mul_le_mul_of_nonneg_left hcross (by norm_num)
      _ = _ := by dsimp [p]; ring

theorem analytic_second {d : ℝ} {s : Shape} (hd : 0 < d) (h : s.Oriented d) :
    U s.c s.e s.b ≤ d-s.r + s.r^2/(16*(d-3*s.r/2)) := by
  have hden := denominator_positive hd h
  have hbr : 2*s.b ≤ s.r := by unfold Shape.r; linarith [h.ba]
  have hcleared := quadraticEnvelopeCleared s.b s.r (d-s.r) h.balanced.b_nonneg hbr (by linarith)
  apply (analytic_first hd h).trans
  apply add_le_add_left
  apply (div_le_div_iff₀ (show 0 < 4*(d-s.r-s.b) by linarith)
    (show 0 < 16*(d-3*s.r/2) by linarith)).mpr
  nlinarith only [hcleared]

theorem analytic_bound {d : ℝ} {s : Shape} (hd : 0 < d) (h : s.Oriented d) :
    U s.c s.e s.b ≤ 49*d/72 :=
  (analytic_second hd h).trans (analyticEnvelopeScalar d s.r hd (Shape.r_interval h).1 (Shape.r_interval h).2)

end Rectangular
