module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NumberFieldIsGalois
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.ResidueConePoints.PrimewiseSpans.EvalAddMonoidHomZMod

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

theorem polynomialMvPolynomial_10 (E : LocalResolutionData L) (F : E.LocalLogConditionRLeTopLeData) (j : ℕ) (hj : j < F.S.r) :
    (artinLSeriesLocalResolutionData_7 F j, artinLSeriesLocalResolutionData_7 F j) ∈ neZeroSubmodule E.ℛ E.g := by
  have h := F.X.valuationIdentity_2
  have h1 := ExportDependsOnTheory.submoduleHASubmodule h
  have h2 := ExportDependsOnTheory.submoduleHASubmodule h1
  have hU : IsUniformLocal fun ω => F.X.U ω := ExportDependsOnTheory.submoduleHASubmodule h2
  have hPullEqCover : IsUniformLocal fun ω => F.X.U ω ⟨j, hj⟩ := GaloisConjugateShifts.ToNNRealLeToNNRealConeTheory.evalAddMonoidHomZMod hU ⟨j, hj⟩
  refine ⟨F.m', F.S.ForAllDataFrameCondition, inferInstance, F.e j, F.e j, fun ω => F.X.U ω ⟨j, hj⟩,
    le_trans F.hOneLeM F.natAbsLeSubgroup, F.hLe_17, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j, F.topLe, hPullEqCover, ?_⟩
  rw [artinLSeriesLocalResolutionData_7, dif_pos hj]

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory

end
