import IntegerVectorChecks

set_option warningAsError true
open scoped BigOperators

namespace BooleanVerification

abbrev Vector (ι : Type) := ι → ℤ

def bit (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

theorem bit_boolean (b : Bool) : bit b = 0 ∨ bit b = 1 := by
  cases b <;> simp

theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> decide

theorem bit_or (a b : Bool) : bit (a || b) = bit a + bit b - bit a * bit b := by
  cases a <;> cases b <;> decide

theorem bit_not (a : Bool) : bit (!a) = 1 - bit a := by
  cases a <;> decide

namespace Vector

variable {ι : Type} [Fintype ι]

def dot (u v : Vector ι) : ℤ := Task008.dot u v

def norm (w : Vector ι) : ℤ := dot w w

/-- The anchor is one on genuine indices and zero on padding. -/
def mass (genuine : ι → Bool) (w : Vector ι) : ℤ :=
  dot w (fun i => bit (genuine i))

def Supported (genuine : ι → Bool) (w : Vector ι) : Prop :=
  ∀ i, genuine i = false → w i = 0

def BooleanOn (genuine : ι → Bool) (w : Vector ι) : Prop :=
  Task008.IsBoolean w ∧ Supported genuine w

theorem sum_zero_term (f : ι → ℤ) (hn : ∀ i, 0 ≤ f i)
    (hz : (∑ i, f i) = 0) (i : ι) : f i = 0 := by
  classical
  have bounds (s : Finset ι) : 0 ≤ ∑ j ∈ s, f j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact add_nonneg (hn j) ih
  have split := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ i)
  have hrest := bounds (Finset.univ.erase i)
  have hi := hn i
  rw [hz] at split
  omega

theorem norm_zero (w : Vector ι) : norm w = 0 ↔ ∀ i, w i = 0 := by
  constructor
  · intro h i
    have hz := sum_zero_term (fun j => w j * w j) (fun j => mul_self_nonneg _) h i
    simpa using hz
  · intro h
    simp [norm, dot, Task008.dot, h]

theorem input_consistency (w expected : Vector ι) :
    norm (fun i => w i - expected i) = 0 ↔ w = expected := by
  rw [norm_zero]
  exact ⟨fun h => funext fun i => sub_eq_zero.mp (h i), fun h i => sub_eq_zero.mpr (congrFun h i)⟩

theorem constant_consistency (genuine : ι → Bool) (w : Vector ι) (e : Bool) :
    norm (fun i => w i - bit e * bit (genuine i)) = 0 ↔
      w = fun i => bit e * bit (genuine i) :=
  input_consistency _ _

theorem not_consistency (genuine : ι → Bool) (u w : Vector ι) :
    norm (fun i => w i + u i - bit (genuine i)) = 0 ↔
      w = fun i => bit (genuine i) - u i := by
  rw [norm_zero]
  constructor
  · intro h
    funext i
    have := h i
    omega
  · intro h i
    rw [congrFun h i]
    ring

theorem output_consistency (w : Vector ι) : norm w = 0 ↔ w = 0 :=
  (norm_zero w).trans ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem mass_of_supported (genuine : ι → Bool) (w : Vector ι)
    (hw : Supported genuine w) : mass genuine w = Task008.mass w := by
  apply Finset.sum_congr rfl
  intro i _
  cases h : genuine i
  · simp [h, hw i h]
  · simp [h]

theorem padded_booleanity (genuine : ι → Bool) (w : Vector ι) :
    norm w = mass genuine w ↔ BooleanOn genuine w := by
  constructor
  · intro h
    have hz : (∑ i, (w i * w i - w i * bit (genuine i))) = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h
    have hn (i : ι) : 0 ≤ w i * w i - w i * bit (genuine i) := by
      cases hg : genuine i
      · simpa [hg] using mul_self_nonneg (w i)
      · simp only [hg, bit_true, mul_one]
        by_cases hle : w i ≤ 0
        · exact sub_nonneg.mpr (hle.trans (mul_self_nonneg _))
        · have hp := mul_nonneg (show 0 ≤ w i by omega) (show 0 ≤ w i - 1 by omega)
          linarith only [hp]
    have hs : Supported genuine w := by
      intro i hi
      simpa [hi] using sum_zero_term _ hn hz i
    exact ⟨(Task008.booleanity w).mp (h.trans (mass_of_supported genuine w hs)), hs⟩
  · rintro ⟨hb, hs⟩
    exact ((Task008.booleanity w).mpr hb).trans (mass_of_supported genuine w hs).symm

theorem and_consistency (genuine : ι → Bool) (u v w : Vector ι)
    (hu : BooleanOn genuine u) (hv : BooleanOn genuine v) :
    (norm w = mass genuine w ∧ dot w u = mass genuine w ∧ dot w v = mass genuine w ∧
      mass genuine w = dot u v) ↔ w = fun i => u i * v i := by
  constructor
  · intro h
    have hs := ((padded_booleanity genuine w).mp h.1).2
    rw [mass_of_supported genuine w hs] at h
    exact funext ((Task008.and_consistency u v w hu.1 hv.1).mp h)
  · intro h
    have hs : Supported genuine w := fun i hi => by simp [congrFun h i, hu.2 i hi]
    rw [mass_of_supported genuine w hs]
    exact (Task008.and_consistency u v w hu.1 hv.1).mpr (congrFun h)

theorem or_consistency (genuine : ι → Bool) (u v w : Vector ι)
    (hu : BooleanOn genuine u) (hv : BooleanOn genuine v) :
    (norm w = mass genuine w ∧ dot w u = mass genuine u ∧ dot w v = mass genuine v ∧
      mass genuine w = mass genuine u + mass genuine v - dot u v) ↔
      w = fun i => u i + v i - u i * v i := by
  rw [mass_of_supported genuine u hu.2, mass_of_supported genuine v hv.2]
  constructor
  · intro h
    have hs := ((padded_booleanity genuine w).mp h.1).2
    rw [mass_of_supported genuine w hs] at h
    exact funext ((Task008.or_consistency u v w hu.1 hv.1).mp h)
  · intro h
    have hs : Supported genuine w := fun i hi => by simp [congrFun h i, hu.2 i hi, hv.2 i hi]
    rw [mass_of_supported genuine w hs]
    exact (Task008.or_consistency u v w hu.1 hv.1).mpr (congrFun h)

theorem polarization (u v : Vector ι) :
    norm (u + v) - norm u - norm v = 2 * dot u v :=
  Task008.polarization u v

theorem exact_half (u v : Vector ι) :
    (norm (u + v) - norm u - norm v) / 2 = dot u v := by
  rw [polarization]
  omega

end Vector
end BooleanVerification
