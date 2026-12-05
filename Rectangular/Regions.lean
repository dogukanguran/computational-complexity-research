import Rectangular.Contraction
import Rectangular.Geometry

set_option warningAsError true

namespace Rectangular
open ExactNorm

/-- Assign contiguous matrix indices to a complete supplied coordinate list. -/
def enumerate {I : Type} [DecidableEq I] (xs : List I) (complete : ∀ i : I, i ∈ xs) :
    I ↪ Fin xs.length :=
  ⟨fun i => ⟨xs.idxOf i,List.idxOf_lt_length (complete i)⟩,
    fun a b he => (List.idxOf_inj (complete a) (complete b)).mp (congrArg Fin.val he)⟩

def cutShape {d : ℕ} (S T : ExactNorm.Shape d) : Shape :=
  ⟨(ExactNorm.Regions.a S T).card,(ExactNorm.Regions.b S T).card,
    (ExactNorm.Regions.c S T).card,(ExactNorm.Regions.e S T).card⟩

theorem cutShape_balanced {d : ℕ} {S T : ExactNorm.Shape d}
    (hS : ExactNorm.Circuit.Balanced S) (hT : ExactNorm.Circuit.Balanced T) :
    (cutShape S T).Balanced d := by
  have ha := ExactNorm.Regions.card_split (ExactNorm.Regions.ab S T)
  have hb := ExactNorm.Regions.card_split (ExactNorm.Regions.ac S T)
  have hc := ExactNorm.Regions.card_split (ExactNorm.Regions.ce S T)
  have hs := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at hs
  obtain ⟨hS1,hS2,_,_⟩ := hS
  obtain ⟨hT1,hT2,_,_⟩ := hT
  have hla : (d : ℝ) ≤ 3*(S.card : ℝ) := by exact_mod_cast hS1
  have hua : 3*(S.card : ℝ) ≤ 2*(d : ℝ) := by exact_mod_cast hS2
  have hlb : (d : ℝ) ≤ 3*(T.card : ℝ) := by exact_mod_cast hT1
  have hub : 3*(T.card : ℝ) ≤ 2*(d : ℝ) := by exact_mod_cast hT2
  have haR : (S.card : ℝ) = (ExactNorm.Regions.a S T).card + (ExactNorm.Regions.b S T).card := by
    exact_mod_cast ha
  have hbR : (T.card : ℝ) = (ExactNorm.Regions.a S T).card + (ExactNorm.Regions.c S T).card := by
    exact_mod_cast hb
  have hcR : (Sᶜ.card : ℝ) = (ExactNorm.Regions.c S T).card + (ExactNorm.Regions.e S T).card := by
    exact_mod_cast hc
  have hsR : (S.card : ℝ) + Sᶜ.card = d := by exact_mod_cast hs
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    dsimp [cutShape,Shape.total] <;> first | exact Nat.cast_nonneg _ | linarith

theorem cut_flipFirst {d : ℕ} (S T : ExactNorm.Shape d) :
    cutShape Sᶜ T = (cutShape S T).flipFirst := by
  simp [cutShape,Shape.flipFirst,ExactNorm.Regions.a,ExactNorm.Regions.b,ExactNorm.Regions.c,
    ExactNorm.Regions.e]

theorem cut_flipSecond {d : ℕ} (S T : ExactNorm.Shape d) :
    cutShape S Tᶜ = (cutShape S T).flipSecond := by
  have ha (U : ExactNorm.Shape d) : U ∩ Tᶜ = U \ T := by
    ext x
    simp
  have hb (U : ExactNorm.Shape d) : U \ Tᶜ = U ∩ T := by
    ext x
    simp
  simp [cutShape,Shape.flipSecond,ExactNorm.Regions.a,ExactNorm.Regions.b,ExactNorm.Regions.c,
    ExactNorm.Regions.e,ha,hb]

theorem cut_exchange {d : ℕ} (S T : ExactNorm.Shape d) :
    cutShape T S = (cutShape S T).exchange := by
  have he : Tᶜ \ S = Sᶜ \ T := by ext x; simp [and_comm]
  have ha : T \ S = Sᶜ ∩ T := by ext x; simp [and_comm]
  have hb : Tᶜ ∩ S = S \ T := by ext x; simp [and_comm]
  simp [cutShape,Shape.exchange,ExactNorm.Regions.a,ExactNorm.Regions.b,ExactNorm.Regions.c,
    ExactNorm.Regions.e,ha,hb,he,Finset.inter_comm]

def flipTerm {d : ℕ} {w : ExactNorm.Width d} (p : ExactNorm.Term w) : ExactNorm.Term w where
  cut := p.cutᶜ
  left := p.right
  right := fun x => p.left (ExactNorm.restrict (by simp) x)

theorem flip_term_value {d : ℕ} {w : ExactNorm.Width d} (p : ExactNorm.Term w) :
    (flipTerm p).value = p.value := by
  funext x
  unfold ExactNorm.Term.value flipTerm
  have h : ExactNorm.restrict (by simp : p.cut ⊆ p.cutᶜᶜ)
      (ExactNorm.restrict (Finset.subset_univ p.cutᶜᶜ) x) =
      ExactNorm.restrict (Finset.subset_univ p.cut) x := rfl
  dsimp only
  rw [h,mul_comm]

theorem exchange_term_dot {d : ℕ} {w : ExactNorm.Width d} (p q : ExactNorm.Term w) :
    BooleanVerification.Vector.dot p.value q.value = BooleanVerification.Vector.dot q.value p.value := by
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

theorem orient_terms {d : ℕ} {w : ExactNorm.Width d} (p q : ExactNorm.Term w) :
    ∃ p' q' : ExactNorm.Term w,
      cutShape p'.cut q'.cut = (cutShape p.cut q.cut).orient ∧
        BooleanVerification.Vector.dot p'.value q'.value = BooleanVerification.Vector.dot p.value q.value := by
  have stage : ∃ p' q' : ExactNorm.Term w,
      cutShape p'.cut q'.cut = (cutShape p.cut q.cut).putMinimum ∧
        BooleanVerification.Vector.dot p'.value q'.value = BooleanVerification.Vector.dot p.value q.value := by
    unfold Shape.putMinimum
    split
    · exact ⟨p,q,rfl,rfl⟩
    split
    · exact ⟨p,flipTerm q,cut_flipSecond p.cut q.cut,by rw [flip_term_value]⟩
    split
    · exact ⟨q,p,cut_exchange p.cut q.cut,exchange_term_dot q p⟩
    · exact ⟨flipTerm p,q,cut_flipFirst p.cut q.cut,by rw [flip_term_value]⟩
  obtain ⟨u,v,he,hv⟩ := stage
  unfold Shape.orient
  dsimp only
  rw [← he]
  split
  · exact ⟨u,v,rfl,hv⟩
  · refine ⟨flipTerm v,flipTerm u,?_,?_⟩
    · change cutShape v.cutᶜ u.cutᶜ = (cutShape u.cut v.cut).turn
      rw [cut_exchange,cut_flipSecond,cut_flipFirst,Shape.turn_legal]
    · rw [flip_term_value,flip_term_value,exchange_term_dot v u,hv]

section Padding
variable {d : ℕ} {w : ExactNorm.Width d} (p q : ExactNorm.Term w)

theorem padding_dimensions (m : ℕ) (hm : 1 ≤ m) (hw : ∀ i, w i ≤ m)
    (hac : (ExactNorm.Regions.a p.cut q.cut).card ≤ (ExactNorm.Regions.e p.cut q.cut).card) :
    Fintype.card (AxisB p q) ≤ m^(ExactNorm.Regions.b p.cut q.cut).card ∧
    Fintype.card (AxisA p q) ≤ m^(ExactNorm.Regions.e p.cut q.cut).card ∧
    Fintype.card (AxisC p q) ≤ m^(ExactNorm.Regions.e p.cut q.cut).card ∧
    Fintype.card (AxisE p q) ≤ m^(ExactNorm.Regions.c p.cut q.cut).card := by
  exact ⟨ExactNorm.coord_bound w m hw _,
    (ExactNorm.coord_bound w m hw _).trans (Nat.pow_le_pow_right (by omega) hac),
    ExactNorm.coord_bound w m hw _,ExactNorm.coord_bound w m hw _⟩

private noncomputable def cardEmbed {I : Type} [Fintype I] {n : ℕ}
    (h : Fintype.card I ≤ n) : I ↪ Fin n :=
  (Fintype.equivFin I).toEmbedding.trans
    ⟨fun i => ⟨i.val,i.isLt.trans_le h⟩,fun _ _ e => Fin.ext (congrArg (fun x : Fin n => x.val) e)⟩

/-- Both contractions can share a witness in row B, inner C and column E order. -/
noncomputable def sameWitnessPlan (m R : ℕ) (hm : 1 ≤ m) (hw : ∀ i, w i ≤ m)
    (hac : (ExactNorm.Regions.a p.cut q.cut).card ≤ (ExactNorm.Regions.e p.cut q.cut).card)
    (W : Witness ℚ (Fin (m^(ExactNorm.Regions.b p.cut q.cut).card))
      (Fin (m^(ExactNorm.Regions.e p.cut q.cut).card)) (Fin (m^(ExactNorm.Regions.c p.cut q.cut).card))
      (Fin R)) : PairPlan p q := by
  let h := padding_dimensions p q m hm hw hac
  exact ⟨⟨_,_,_,R,cardEmbed h.1,cardEmbed h.2.1,cardEmbed h.2.2.2,W⟩,
    ⟨_,_,_,R,cardEmbed h.1,cardEmbed h.2.2.1,cardEmbed h.2.2.2,W⟩⟩

theorem sameWitnessPlan_valid (m R : ℕ) (hm : 1 ≤ m) (hw : ∀ i, w i ≤ m)
    (hac : (ExactNorm.Regions.a p.cut q.cut).card ≤ (ExactNorm.Regions.e p.cut q.cut).card)
    (W : Witness ℚ (Fin (m^(ExactNorm.Regions.b p.cut q.cut).card))
      (Fin (m^(ExactNorm.Regions.e p.cut q.cut).card)) (Fin (m^(ExactNorm.Regions.c p.cut q.cut).card))
      (Fin R)) (H : W.Valid) : PairPlan.Valid p q (sameWitnessPlan p q m R hm hw hac W) :=
  ⟨H,H⟩

end Padding
end Rectangular
