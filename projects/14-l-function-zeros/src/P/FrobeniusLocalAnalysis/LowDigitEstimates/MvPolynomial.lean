module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.FinrankBoundLeSubmodule

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisTopTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mvPolynomialInProof_4 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (a s : MeasurableBddAboveCarrier L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → MeasurableBddAboveCarrier.subringInProof_3 E.g m a → MeasurableBddAboveCarrier.subringInProof_3 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s → E.NumberFieldCloseLogHeightSetupData m r E.top →
      ∀ (D D' A : MixedSampleSpace → expIdentity E.w.D E.top) (W : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData E.υ)),
        IsUniformLocal D → IsUniformLocal (pairVariables W D') → IsUniformLocal A → eventProbability (fun ω => E.finrankBound r D ω ≠ E.finrankBound r D' ω) ≤ E.sc.τ / 8 →
        eventProbability (fun ω => E.w.submoduleInProof_5 1 A ω ≠ E.w.submoduleInProof_5 1 W ω + 1 * E.w.submoduleInProof_5 1 D' ω) ≤ E.sc.τ / 8 →
        rangeIoi_5 m a a - (E.Z ^ k)⁻¹ ≤ conePairing (E.rangeInclusion a (E.localResolutionData E.υ) W ⊞₂ E.rangeInclusion s E.top D) (E.rangeInclusion a E.top A) := by
  exact finrankBoundLeSubmodule

end ArtinLSeries.LocalResolutionData.IsGaloisTopTheory

end
