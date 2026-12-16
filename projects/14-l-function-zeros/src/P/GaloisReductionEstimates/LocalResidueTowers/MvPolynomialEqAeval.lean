module

public import P.GaloisReductionEstimates.LocalResidueTowers.ToNNReal
public import P.GaloisReductionEstimates.LocalResidueTowers.FinrankBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mvPolynomialEqAeval_4 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) :
    ∀ {m : ℕ} (C : MixedSampleSpace → Fin m), IsUniformLocal (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      IsDeterminedBy C (fun ω => (F.X.V ω, F.X.A ω)) →
      IsDeterminedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      spanUniv_19 F ⊞₂ spanUniv_20 F C = toNNRealInProof_17 F := by
  intro m C hU hC hAlgebraMapMemA
  rw [REqRangeEqIcoTheory.spanUnivEqSpan_2 F C hU hC hAlgebraMapMemA, REqRangeEqIcoTheory.toNNRealEqSpan F]
  unfold boxSum
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [Finset.mem_toList, Finset.mem_range] at hj
  rw [REqRangeEqIcoTheory.finrankBoundIdentity_35 F C hC hAlgebraMapMemA hj]

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2

end
