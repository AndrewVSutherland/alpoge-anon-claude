module
public import P.GaloisReductionEstimates.LocalResidueTowers.ToNNReal
public import P.GaloisReductionEstimates.LocalResidueTowers.ToNNReal2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.IsGaloisMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanUnivBound_5 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      ∀ {m : ℕ} (C : MixedSampleSpace → Fin m), IsUniformLocal (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      IsDeterminedBy C (fun ω => (F.X.V ω, F.X.A ω)) →
      IsDeterminedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.isUnitIffEval (spanUniv_19 F)) + conePairing F.B (spanUniv_20 F C) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.isUnitIffEval (spanUniv_19 F ⊞₂ spanUniv_20 F C)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ m C hU hC hAlgebraMapMemA => ?_⟩
  have logInProof_154 := ZeroFreeHalfPlane.matrixBound_12 E.S.surjectiveIffValuation (valueEqZero_545 F) (spanUnivEqZero_5 F) (spanUnivEqZero_2 F C (hU.1.rootSharpMordellConjecture fun ω ω' e => congrArg Prod.snd e))
  rw [spanUnivEqZero_4 F C hU hC hAlgebraMapMemA, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at logInProof_154
  have hZImpl : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.hZBound
  have hε : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.hValuePos.le (inv_nonneg.2 (pow_nonneg hZImpl.le k))
  exact le_trans (sub_le_self _ hε) logInProof_154

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.IsGaloisMeasureTheoryTheory

end
