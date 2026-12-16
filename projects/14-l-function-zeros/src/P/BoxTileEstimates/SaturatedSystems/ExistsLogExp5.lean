module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.SaturatedSystems.ExistsLogExp6
public import P.BoxTileEstimates.SaturatedSystems.Order
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem existsLogExp_8 (hTS : CoefficientNets.ArtinLSeriesCondition) (hdropHyp : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →

      sc.ω.EvalGtNcardCondition (Θ ^ (-(A : ℝ))) fun P =>
        DistSubmoduleCondition (Θ ^ (-(A : ℝ))) (coreInProof_17 (w := w) sc.n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f))) P)
          (coreInProof sc.n ϖ r 0 g f P) := by
  obtain ⟨countablePolynomial, hP⟩ := RpowNegRpowPosOfPosTheory_2.existsLogExp_5 hTS hdropHyp
  obtain ⟨isAdicCompleteSpan, hO⟩ := HQQHchainTheory.order hTS hdropHyp
  refine ⟨max countablePolynomial isAdicCompleteSpan, fun ce hce A => ?_⟩
  obtain ⟨A', hHOLeMaxRight, hO'⟩ := hO ce ((le_max_right _ _).trans hce) A
  obtain ⟨C, hCommIdentity, hP'⟩ := hP ce ((le_max_left _ _).trans hce) A'
  refine ⟨C, max hCommIdentity hHOLeMaxRight, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn realInProof_61 hmarkedImpl hPowLeT logInProof_151 hβ hη ϖ i₀ hC hK hϖ f hf ht
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hW.2.2.1
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hG1Impl : (1 : ℝ) ≤ sc.G := (one_le_pow₀ logInProof_149).trans hG
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have maxInProof_2 : ∀ c' : ℕ, c' ≤ max hCommIdentity hHOLeMaxRight → SubringOrderExponentTestData c' sc g sc.T := fun c' hc => SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hW coefficientNormInProof hc
  have mG : ∀ c' : ℕ, c' ≤ max hCommIdentity hHOLeMaxRight → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc =>
    (pow_le_pow_right₀ logInProof_149 hc).trans hG
  have hSubsetAdjoinIdentity_3 : ∀ c' : ℕ, c' ≤ max hCommIdentity hHOLeMaxRight → sc.G ^ c' ≤ sc.ω.Λ := fun c' hc =>
    (pow_le_pow_right₀ hG1Impl hc).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ max hCommIdentity hHOLeMaxRight → Θ ^ c' ≤ sc.T := fun c' hc =>
    (pow_le_pow_right₀ hOneStrictBound_2 hc).trans hPowLeT
  have primeInProof_32 := hP' w sc g (ParWidthFactorialBoundTestData.mono (le_max_left _ _) hR) (maxInProof_2 _ (le_max_left _ _)) (mG _ (le_max_left _ _)) hT
    (hSubsetAdjoinIdentity_3 _ (le_max_left _ _)) he Θ r k h1 hk hrn realInProof_61 hmarkedImpl (mΘ _ (le_max_left _ _)) logInProof_151 hβ hη ϖ i₀ hC hK hϖ f hf ht
  exact hO' w sc g (ParWidthFactorialBoundTestData.mono (le_max_right _ _) hR) (maxInProof_2 _ (le_max_right _ _)) (mG _ (le_max_right _ _)) hT
    (hSubsetAdjoinIdentity_3 _ (le_max_right _ _)) he Θ r k h1 hk hrn realInProof_61 hmarkedImpl (mΘ _ (le_max_right _ _)) logInProof_151 hβ hη ϖ i₀ hK hϖ f hf ht primeInProof_32

end ArtinLSeries.FullImpl
