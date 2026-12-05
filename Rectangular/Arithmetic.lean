import Rectangular.Contraction
import Rectangular.Block
import ResearchSupport.ExactDivision

set_option warningAsError true
open scoped BigOperators Rectangular

namespace Rectangular
namespace Witness

def map {R S I J K T : Type} [Semiring R] [Semiring S] (f : R →+* S)
    (W : Witness R I J K T) : Witness S I J K T :=
  ⟨fun t p => f (W.left t p), fun t p => f (W.right t p), fun t p => f (W.out t p)⟩

theorem map_valid {R S I J K T : Type} [CommSemiring R] [CommSemiring S]
    [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (f : R →+* S) {W : Witness R I J K T} (h : W.Valid) : (W.map f).Valid := by
  intro p q z
  have he : (W.map f).coefficient p q z = f (W.coefficient p q z) := by
    simp [coefficient,map]
  rw [he,h]
  split <;> simp

end Witness

def commonDen {A : Type} [Fintype A] (f : A → ℚ) : ℕ := ∏ i, (f i).den

theorem commonDen_pos {A : Type} [Fintype A] (f : A → ℚ) : 0 < commonDen f := by
  classical
  have aux (s : Finset A) : 0 < ∏ i ∈ s, (f i).den := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact Nat.mul_pos (Rat.den_pos _) ih
  exact aux Finset.univ

def clear {A : Type} [Fintype A] (f : A → ℚ) (a : A) : ℤ :=
  (commonDen f / (f a).den : ℕ) * (f a).num

theorem clear_cast {A : Type} [Fintype A] (f : A → ℚ) (a : A) :
    (clear f a : ℚ) = (commonDen f : ℚ) * f a := by
  obtain ⟨k,hk⟩ : (f a).den ∣ commonDen f :=
    Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ a)
  unfold clear
  rw [hk, Nat.mul_div_cancel_left _ (Rat.den_pos _)]
  push_cast
  have hn : ((f a).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos (f a)).ne'
  have hmul : ((f a).den : ℚ)*f a = (f a).num := by
    calc
      _ = f a*((f a).den : ℚ) := mul_comm _ _
      _ = ((f a).num / ((f a).den : ℚ))*((f a).den : ℚ) :=
        congrArg (fun x : ℚ => x*((f a).den : ℚ)) (Rat.num_div_den (f a)).symm
      _ = _ := div_mul_cancel₀ _ hn
  calc
    _ = (k : ℚ)*(((f a).den : ℚ)*f a) := by rw [hmul]
    _ = _ := by ring

section ClearWitness
variable {I J K T : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype T]

def clearedWitness (W : Witness ℚ I J K T) : Witness ℤ I J K T where
  left t p := clear (fun q : T × (I × J) => W.left q.1 q.2) (t,p)
  right t p := clear (fun q : T × (J × K) => W.right q.1 q.2) (t,p)
  out t p := clear (fun q : T × (I × K) => W.out q.1 q.2) (t,p)

def clearLeft (W : Witness ℚ I J K T) : ℕ :=
  commonDen (fun q : T × (I × J) => W.left q.1 q.2)
def clearRight (W : Witness ℚ I J K T) : ℕ :=
  commonDen (fun q : T × (J × K) => W.right q.1 q.2)
def clearOut (W : Witness ℚ I J K T) : ℕ :=
  commonDen (fun q : T × (I × K) => W.out q.1 q.2)

def scale (W : Witness ℚ I J K T) : ℤ := (clearLeft W : ℤ) * clearRight W * clearOut W

theorem scale_pos (W : Witness ℚ I J K T) : 0 < scale W := by
  apply mul_pos (mul_pos _ _) _
  · exact_mod_cast (commonDen_pos (fun q : T × (I × J) => W.left q.1 q.2))
  · exact_mod_cast (commonDen_pos (fun q : T × (J × K) => W.right q.1 q.2))
  · exact_mod_cast (commonDen_pos (fun q : T × (I × K) => W.out q.1 q.2))

private theorem linear_clear {P : Type} [Fintype P] (a : P → ℤ) (b : P → ℚ)
    (D : ℕ) (h : ∀ j, (a j : ℚ) = (D : ℚ)*b j) (x : P → ℤ) :
    (↑(Witness.linear (R := ℤ) a x) : ℚ) = (D : ℚ) * Witness.linear (R := ℚ) b (fun j => (x j : ℚ)) := by
  unfold Witness.linear
  simp only [Int.cast_sum, Int.cast_mul, h, Finset.mul_sum, mul_assoc]

theorem cleared_scalar (W : Witness ℚ I J K T) [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (h : W.Valid) (X : Mat ℤ I J) (Y : Mat ℤ J K) (p : I × K) :
    (clearedWitness W).run X Y p = scale W * mm X Y p := by
  have hl (t : T) := linear_clear ((clearedWitness W).left t) (W.left t) (clearLeft W)
    (fun q => clear_cast (fun u : T × (I × J) => W.left u.1 u.2) (t,q)) X
  have hr (t : T) := linear_clear ((clearedWitness W).right t) (W.right t) (clearRight W)
    (fun q => clear_cast (fun u : T × (J × K) => W.right u.1 u.2) (t,q)) Y
  have ho (t : T) : ((clearedWitness W).out t p : ℚ) = clearOut W * W.out t p :=
    clear_cast (fun u : T × (I × K) => W.out u.1 u.2) (t,p)
  have he : ((clearedWitness W).run X Y p : ℚ) = (scale W : ℚ) *
      W.run (fun u => (X u : ℚ)) (fun u => (Y u : ℚ)) p := by
    unfold Witness.run
    simp only [Int.cast_sum,Int.cast_mul,hl,hr,ho,Finset.mul_sum,scale,Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [W.correct h,mm_cast_int,← Int.cast_mul] at he
  exact_mod_cast he

def clearedRun (W : Witness ℚ I J K T) (X : Mat ℤ I J) (Y : Mat ℤ J K) : Mat ℤ I K :=
  fun p => (clearedWitness W).run X Y p / scale W

theorem cleared_exact (W : Witness ℚ I J K T) [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (h : W.Valid) (X : Mat ℤ I J) (Y : Mat ℤ J K) (p : I × K) :
    clearedRun W X Y p = mm X Y p ∧ (clearedWitness W).run X Y p % scale W = 0 :=
  recoverSignedProduct _ _ _ (scale_pos W) (cleared_scalar W h X Y p)

end ClearWitness
end Rectangular
