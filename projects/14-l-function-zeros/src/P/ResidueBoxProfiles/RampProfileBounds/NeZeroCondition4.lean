module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.NeZeroCondition
public import P.ResidueBoxProfiles.RationalPointProperty.NeZeroCondition
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def NeZeroCondition_7 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q Q₂ : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → h * sc.T ^ 2 * Q₂ ≤ Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup →
    Real.log FixMemMvPolynomialSymplecticGroup ≤ US → 2 * Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → envInProof ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      (∀ J₂ : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc Q₂ ((matrixInProof_145 (β := β) h η k₀ x).of_applyInProof h η),
        Le zMod_2 (famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)
          ((C * ResidueFamilyEstimates.oneInProof sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))) ∧
      Le zMod_2 (famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (FamImpl.filterLocal 1 : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) (C * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))) ∧
      Le (fun a d => zMod_2 a (-d)) (famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (FamImpl.filterLocal 1 : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂)) (C * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))

theorem maxMono : NeZeroCondition_7 := by
  obtain ⟨c₁, C₁, h₁⟩ := CardEqZeroIffEnvTheory.logBoundMax
  obtain ⟨c₂, C₂, h₂⟩ := CardEqZeroIffEnvTheory.cardIsEmpty
  refine ⟨max c₁ c₂, max (max C₁ C₂) 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q Q₂ _ _ _ R₀ hN hR hOneLeMul_3 hQ hClog hLogEqLogLeLog_3 hL2 hzcImpl sqrtInProof_28 sqrtInProof_27 hY hR₁ hR₂ J
  have ho := h₁ hN (ParWidthFactorialBoundTestData.mono (le_max_left _ _) hR) hOneLeMul_3 hQ hClog hLogEqLogLeLog_3 hL2 hzcImpl sqrtInProof_28 sqrtInProof_27 hY hR₁ hR₂ J
  have hp := h₂ hN (ParWidthFactorialBoundTestData.mono (le_max_right _ _) hR) hOneLeMul_3 hQ hClog hLogEqLogLeLog_3 hL2 hzcImpl sqrtInProof_28 sqrtInProof_27 hR₁ hR₂ J
  have he : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _
  have hPowEqLeTrans_6 : ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.tEqLeSelfPowLe]) (by norm_num)
  have hη : 0 ≤ η := hN.hValuePos_2.le
  have hM := Real.sqrt_nonneg (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ)
  have realInProof_61 := Real.sqrt_nonneg ((r : ℝ) * Θ)
  have hC0Impl : (0 : ℝ) ≤ max (max C₁ C₂) 0 := le_max_right _ _
  have hcomapImpl : C₁ ≤ max (max C₁ C₂) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have submoduleMatrix_8 : C₂ ≤ max (max C₁ C₂) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hAddIdentity_11 : C₂ * ResidueFamilyEstimates.oneInProof sc 5 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) ≤
      max (max C₁ C₂) 0 * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul submoduleMatrix_8 hPowEqLeTrans_6 he hC0Impl) hM
  refine ⟨fun J₂ => actInProof (ho J₂) ?_, actInProof hp.1 hAddIdentity_11, actInProof hp.2 hAddIdentity_11⟩
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hcomapImpl (he.trans hPowEqLeTrans_6))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcomapImpl hη) realInProof_61)) hM

end ArtinLSeries.CutOutInWeightImpl
