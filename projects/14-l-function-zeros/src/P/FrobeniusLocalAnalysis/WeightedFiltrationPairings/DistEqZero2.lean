module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.InvLeOne
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SpanUnivBound2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistEqZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distEqZero_3 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
      dist F.grpOver F.x' ≤ E.g.β * (E.Z ^ k)⁻¹ ∧ E.S.integralIdentity F.grpOver = 0 :=
  MemClosedBallAbsLeSqrtTheory.distEqZero hH

end ArtinLSeries.LocalResolutionData

end
