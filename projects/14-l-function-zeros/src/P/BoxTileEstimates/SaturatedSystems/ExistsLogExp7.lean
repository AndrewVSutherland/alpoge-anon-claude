module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
import P.BoxTileEstimates.SaturatedSystems.LogBoundHdropHyp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem existsLogExp_10 (hTS : CoefficientNets.ArtinLSeriesCondition) (hdropHyp : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.EvalGtNcardCondition (Θ ^ (-(A : ℝ))) fun P =>
        DistSubmoduleCondition (Θ ^ (-(A : ℝ))) (coreInProof sc.n ϖ m k g f P) (coreInProof_21 (w := w) r m k sc.n g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P) := by
  exact SysMeasurableSumTheory.existsLogExp_9 (SysMeasurableSumTheory.logBoundHdropHyp hTS hdropHyp)

end ArtinLSeries.FullImpl
