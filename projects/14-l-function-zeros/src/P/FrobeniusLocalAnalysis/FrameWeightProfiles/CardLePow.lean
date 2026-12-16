module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisResidueFamilies.DepthFamilyDistances.DistLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.CoeToNNRealPowLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cardLePow_45 (E : LocalResolutionData L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.intermediateFieldAlgebraicClosure ≤ E.Z ^ 2 := by
  have hD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    rw [ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.HstAbsDistSubLeTheory.cardIdentity_101 E.w]
    have h5 := E.mBound
    have h1 : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) < ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast h1
    linarith [E.pow_le]
  have hK : (E.intermediateFieldAlgebraicClosure : ℝ) ≤ E.Z := by
    have h2 := E.hLe_11
    have : E.intermediateFieldAlgebraicClosure ≤ E.g.K := by
      rw [E.valuationIdentityIdentity_5]
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (by exact_mod_cast this) E.monotoneLe_2
  have hZ0 : 0 ≤ E.Z := by linarith [E.hZBound]
  calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.intermediateFieldAlgebraicClosure ≤ E.Z * E.Z := mul_le_mul hD hK (Nat.cast_nonneg _) hZ0
    _ = E.Z ^ 2 := by ring

end ArtinLSeries.LocalResolutionData.CoeToNNRealPowLeTheory

end

