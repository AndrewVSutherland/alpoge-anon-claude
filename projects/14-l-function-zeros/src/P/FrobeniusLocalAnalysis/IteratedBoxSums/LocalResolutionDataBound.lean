module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PowLeSqrt
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.CNePolynomial
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.SupportIdentity
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.AIdentity
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ValuationIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataBound_5 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.B (E.S.isUnitIffEval (F.u)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.isUnitIffEval (F.u ⊞₂ REqIsGaloisTheory_2.spanUniv_12 F)) := by
  intro k
  obtain ⟨κ, cs, hs⟩ := REqRLeTheory.cNePolynomial hH
  obtain ⟨kroneckerMapEqTrace, cr, hr⟩ := matrixBound_51 (L := L) κ (k + 1)
  obtain ⟨valueEqZero_48, co, ho⟩ := REqRLeTheory.supportIdentity hH (kroneckerMapEqTrace + 1)
  obtain ⟨cp, hp⟩ := REqRLeTheory.aIdentity hH (kroneckerMapEqTrace + 1)
  obtain ⟨cl, hl⟩ := REqRLeTheory.valuationIdentity_5 hH (k + 1)
  refine ⟨valueEqZero_48, cs + cr + co + cp + cl, ?_⟩
  intro E hE F hR
  obtain ⟨hy0, hynImpl, hu0, hunImpl, hw0, hwn⟩ := hs E (hE.mono (by omega)) F
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hb : 0 < E.g.β := E.g.hValuePos
  have ho' := ho E (hE.mono (by omega)) F hR
  have hp' := hp E (hE.mono (by omega)) F
  have hl' := hl E (hE.mono (by omega)) F
  have hAlgebraicIndependentGt : 2 * E.Z⁻¹ ≤ 1 := by
    calc 2 * E.Z⁻¹ = 2 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one hZ0]; linarith
  have h2 : 2 * (E.Z ^ (kroneckerMapEqTrace + 1))⁻¹ ≤ (E.Z ^ kroneckerMapEqTrace)⁻¹ := by
    have hi : 0 ≤ (E.Z ^ kroneckerMapEqTrace)⁻¹ := inv_nonneg.2 (pow_nonneg hZ0.le _)
    calc 2 * (E.Z ^ (kroneckerMapEqTrace + 1))⁻¹ = (E.Z ^ kroneckerMapEqTrace)⁻¹ * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.Z ^ kroneckerMapEqTrace)⁻¹ * 1 := mul_le_mul_of_nonneg_left hAlgebraicIndependentGt hi
      _ = (E.Z ^ kroneckerMapEqTrace)⁻¹ := mul_one _
  have hdefImpl : conePairing (E.S.polynomialIdentity (REqRLeTheory.u₀ F)) (E.S.polynomialIdentity (REqRLeTheory.hasStrictFDerivAtInProof F)) - conePairing (REqRLeTheory.u₀ F) (REqRLeTheory.hasStrictFDerivAtInProof F) ≤
      (E.Z ^ kroneckerMapEqTrace)⁻¹ := by linarith
  have logInProof_154 := hr E (hE.mono (by omega)) F.B (REqRLeTheory.u₀ F) (REqRLeTheory.hasStrictFDerivAtInProof F) hy0 hu0 hw0 hynImpl hunImpl hwn hdefImpl
  rw [REqRLeTheory.spanUnivIdentity_8, ← REqRLeTheory.rangeIdentity_8] at logInProof_154
  have hErrBound : E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hi : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hb.le (inv_nonneg.2 (pow_nonneg hZ0.le _))
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 = (E.g.β * (E.Z ^ k)⁻¹) * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left hAlgebraicIndependentGt hi
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2

end
