module
public import P.Framework.DyadicCycleBound.SumProductFormulas.RangeIdentity
public import P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PrimeCharPCondition_11
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛 : MatrixSubmoduleSrcData}

lemma cardIdentity_56 : card 𝓛.subringMvPolynomial = 2 ^ (card 𝓛.matrixSubmodule * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [MatrixSubmoduleSrcData.subringMvPolynomial, pow_mul]

lemma cardIdentity_55 : card 𝓛.subalgebraInProof_8 = 2 ^ ((𝓛.k₀ + card 𝓛.matrixSubmodule_4 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [MatrixSubmoduleSrcData.subalgebraInProof_8, pow_mul]

lemma submoduleLeCard_2 {D toSubmoduleInProof_3 : ℕ} {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} (hE : ∀ z, idealEqLog D (E z) ≤ 2 ^ toSubmoduleInProof_3) (x : zMod 𝓛.T → 𝓛.submonoidEnd_2 → F) :
    idealEqLog D (𝓛.oneLeValuation (submoduleInProof_98 E) x) ≤ 2 ^ (card 𝓛.TwoNegCondition * (card 𝓛.submoduleInProof_25 * 2 ^ (𝓛.l + 1) + toSubmoduleInProof_3) * 2 ^ 𝓛.T) := by
  have hB : card (zMod 𝓛.T) = 2 ^ 𝓛.T := by simp
  have e : card 𝓛.TwoNegCondition * (card 𝓛.submoduleInProof_25 * 2 ^ (𝓛.l + 1) + toSubmoduleInProof_3) * 2 ^ 𝓛.T =
      card 𝓛.TwoNegCondition * card 𝓛.submoduleInProof_25 * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T + card (zMod 𝓛.T) * (card 𝓛.TwoNegCondition * toSubmoduleInProof_3) := by
    rw [hB]; ring
  rw [e]
  unfold MatrixSubmoduleSrcData.oneLeValuation
  refine sumLePow_5 (by simp [pow_mul]) fun sl => ?_
  rw [← mul_assoc, mul_comm]
  unfold submoduleInProof_98
  refine mulLePow_22 (prodLeCard_3 fun g => prodLeCard_3 fun j => hE _) ((SignTypeExactsCondition.adjoinEqTop _).mul ?_)
  unfold submoduleInProof_93 PrImpl
  exact SignTypeExactsCondition.adjoinEqTop _

lemma submoduleInProof_273 {i : ℕ} {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} (hE : ∀ z, CoeffSupportCondition 0 i (E z)) (x : zMod 𝓛.T → 𝓛.submonoidEnd_2 → F) :
    CoeffSupportCondition 0 i (𝓛.oneLeValuation (submoduleInProof_98 E) x) := by
  refine CoeffSupportCondition.mprInProof fun sl _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul ((SignTypeExactsCondition.adjoinEqTop _).epImpl.mul ?_)
  exact CoeffSupportCondition.inlMemInr fun g _ => CoeffSupportCondition.inlMemInr fun j _ => hE _

abbrev TopIntSmulSubData (𝓛 : MatrixSubmoduleSrcData) :=
  Fin (𝓛.H + 1) → (zMod 𝓛.T → 𝓛.submonoidEnd_2 → F) → (zMod 𝓛.T → 𝓛.subalgebraValuationSubring → F) → (zMod 𝓛.T → 𝓛.subalgebraValuationSubring → F) → submoduleInProof_3

variable {x : ℕ} (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (w : zMod 𝓛.T × Fin 𝓛.matrixInProof_10 → submoduleInProof_6 (𝓛.l + 1)) (h : ℕ)

def submoduleInProof_387 (γ : 𝓛.subalgebraInProof_8) (x s : 𝓛.subringMvPolynomial) : submoduleInProof_3 := rangeIdentity_5 h * (adjoinEqTop (P.good fun g k => γ g (.inl k)) *
  ((P.cardBound_3 fun g k => γ g (.inl k)).submoduleInProof_168 γ w * (P.cardBound_3 fun g k => γ g (.inl k)).submoduleInProof_164 0 γ x s))
def submoduleInProof_467 (γ : 𝓛.subalgebraInProof_8) (x s : 𝓛.subringMvPolynomial) : submoduleInProof_3 := (P.cardBound_3 fun g k => γ g (.inl k)).submoduleInProof_164 1 γ x s

lemma rangeIdentityEqSubmodule (subalgebraMatrix : TopIntSmulSubData 𝓛) (xl ofRealMulVec : 𝓛.subringMvPolynomial) : rangeIdentity_5 h * P.natDegreeIdentity w subalgebraMatrix xl ofRealMulVec =
    aevalNeIdeal 𝓛.toFunSuccAbove (submoduleInProof_387 P w h) (submoduleInProof_467 P) (fun c z => subalgebraMatrix c ((P.cardBound_3 fun g k => z.1 g (.inl k)).comapIffValuation c z)) xl ofRealMulVec :=
  subalgebraMatrixIdentity _ _ _ _

lemma submoduleInProof_423 (γ : 𝓛.subalgebraInProof_8) (x s : 𝓛.subringMvPolynomial) : SignTypeExactsCondition (submoduleInProof_467 P γ x s) := SignTypeExactsCondition.adjoinEqTop _

lemma submoduleInProof_382 {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.subalgebraInProof_8) (x s : 𝓛.subringMvPolynomial) : CoeffSupportCondition 0 i (submoduleInProof_387 P w h γ x s) :=
  ((rangeIdentity_29 h).mono le_rfl hi).mul ((SignTypeExactsCondition.adjoinEqTop _).mul ((SignTypeExactsCondition.adjoinEqTop _).mul (SignTypeExactsCondition.adjoinEqTop _))).epImpl

lemma submoduleLePow_13 {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.subalgebraInProof_8) (x s : 𝓛.subringMvPolynomial) :
    idealEqLog D (submoduleInProof_387 P w h γ x s) ≤ 2 ^ m :=
  powBoundInProof_145 (mulLePow_22 (rangeIdentityLePow hD h) ((SignTypeExactsCondition.adjoinEqTop _).mul ((SignTypeExactsCondition.adjoinEqTop _).mul (SignTypeExactsCondition.adjoinEqTop _)))) hm

variable {frameInProof : Frame} {i k c m g r : ℕ} {subalgebraMatrix submoduleSubalgebraMatrix_2 : TopIntSmulSubData 𝓛}

lemma frameGt_3 (H : ∀ j, SubmoduleSpanCondition_3 frameInProof h (i + j.1 * k) k c (subalgebraMatrix j) (submoduleSubalgebraMatrix_2 j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, CoeffSupportCondition 0 i (subalgebraMatrix j z a b)) (e' : ∀ j z a b, CoeffSupportCondition 0 (i + j.1 * k + k) (submoduleSubalgebraMatrix_2 j z a b))
    (n : ∀ j z a b, idealEqLog frameInProof.D (subalgebraMatrix j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, idealEqLog frameInProof.D (submoduleSubalgebraMatrix_2 j z a b) ≤ 2 ^ m)
    (hm : h / frameInProof.D + 1 ≤ m) (hΓ : card 𝓛.subalgebraInProof_8 ≤ 2 ^ g) (hS : card 𝓛.subringMvPolynomial ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    CondSuccCondition frameInProof.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (frameInProof.ρ h r * card 𝓛.subalgebraInProof_8 * card 𝓛.subringMvPolynomial / 2 ^ frameInProof.Δ))
      (fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H i (rangeIdentity_5 h * P.natDegreeIdentity w subalgebraMatrix xl ofRealMulVec))
      fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H (i + (𝓛.H + 1) * k) (rangeIdentity_5 h * P.natDegreeIdentity w submoduleSubalgebraMatrix_2 xl ofRealMulVec) := by
  have L := frameGt_6 (frameInProof := frameInProof) (h := h) (i := i) (k := k) (c := c) (m := m) (g := g) (Γ := 𝓛.subalgebraInProof_8) (hExpIdentityIdentity := 𝓛.subringMvPolynomial)
    (EquivPermCondition_4 := 𝓛.subringMvPolynomial) 𝓛.toFunSuccAbove (submoduleInProof_387 P w h) (submoduleInProof_467 P)
    (fun j (z : 𝓛.subalgebraInProof_8 × 𝓛.subalgebraMatrixSubmodule × 𝓛.subalgebraMatrixSubmodule) => subalgebraMatrix j ((P.cardBound_3 fun g' k' => z.1 g' (.inl k')).comapIffValuation j z))
    (fun j (z : 𝓛.subalgebraInProof_8 × 𝓛.subalgebraMatrixSubmodule × 𝓛.subalgebraMatrixSubmodule) => submoduleSubalgebraMatrix_2 j ((P.cardBound_3 fun g' k' => z.1 g' (.inl k')).comapIffValuation j z))
    (fun j => frameGt_5 (Z' := 𝓛.subalgebraInProof_8 × 𝓛.subalgebraMatrixSubmodule × 𝓛.subalgebraMatrixSubmodule) (H j) fun z => (P.cardBound_3 fun g' k' => z.1 g' (.inl k')).comapIffValuation j z)
    (submoduleInProof_382 P w h hi) (fun γ x s => (submoduleInProof_423 P γ x s).epImpl) (fun j z a b => e j _ a b)
    (fun j z a b => by rw [show i + (j.1 + 1) * k = i + j.1 * k + k by ring]; exact e' j _ a b)
    (submoduleLePow_13 P w h frameInProof.valuePos_26 hm) (fun γ x s => powBoundInProof_213 (submoduleInProof_423 P γ x s))
    (fun j z a b => n j _ a b) (fun j z a b => n' j _ a b) hΓ hS (le_trans (le_of_eq (by ring)) hc)
  refine (L.congr (fun xl ofRealMulVec => by rw [rangeIdentityEqSubmodule]) fun xl ofRealMulVec => by rw [rangeIdentityEqSubmodule]).mono ?_
  have hρ := matrixZModBound frameInProof h (show i + (𝓛.H + 1) * k ≤ r from hr)
  rw [mul_div_assoc']
  push_cast
  simp only [mul_assoc]
  gcongr

lemma coreConditionFrame (hi : 1 ≤ i) (e : ∀ j z a b, CoeffSupportCondition 0 i (subalgebraMatrix j z a b)) (n : ∀ j z a b, idealEqLog frameInProof.D (subalgebraMatrix j z a b) ≤ 2 ^ m)
    (hm : h / frameInProof.D + 1 ≤ m) (hΓ : card 𝓛.subalgebraInProof_8 ≤ 2 ^ g) (hS : card 𝓛.subringMvPolynomial ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + frameInProof.s ≤ frameInProof.H i) (xl ofRealMulVec : 𝓛.subringMvPolynomial) :
    CoreCondition (1 / 2 ^ frameInProof.s) (comapBoundZeroLeOneLe frameInProof.H i (rangeIdentity_5 h * P.natDegreeIdentity w subalgebraMatrix xl ofRealMulVec))
      (comapBoundZeroLeOneLe frameInProof.H (i + 1) (rangeIdentity_5 h * P.natDegreeIdentity w subalgebraMatrix xl ofRealMulVec)) := by
  rw [rangeIdentityEqSubmodule]
  have ce : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.subalgebraInProof_8 × 𝓛.subalgebraMatrixSubmodule × 𝓛.subalgebraMatrixSubmodule) a b,
      CoeffSupportCondition 0 (i + 1) (subalgebraMatrix j ((P.cardBound_3 fun g' k' => z.1 g' (.inl k')).comapIffValuation j z) a b) :=
    fun j z a b => (e j _ a b).mono le_rfl (by omega)
  have cn : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.subalgebraInProof_8 × 𝓛.subalgebraMatrixSubmodule × 𝓛.subalgebraMatrixSubmodule) a b,
      idealEqLog frameInProof.D (subalgebraMatrix j ((P.cardBound_3 fun g' k' => z.1 g' (.inl k')).comapIffValuation j z) a b) ≤ 2 ^ m :=
    fun j z a b => n j _ a b
  exact trunc (subalgebraMatrix_4 𝓛.toFunSuccAbove (submoduleInProof_382 P w h (by omega)) (fun γ x s => (submoduleInProof_423 P γ x s).epImpl) ce _ _)
    (subalgebraMatrixLePow 𝓛.toFunSuccAbove (submoduleLePow_13 P w h frameInProof.valuePos_26 hm) (fun γ x s => powBoundInProof_213 (submoduleInProof_423 P γ x s))
      cn hΓ hS _ _) (le_trans (le_of_eq (by ring)) hc)

end
end ArithmeticProofFramework.DyadicCycleBound.PrimeCharPCondition_11
