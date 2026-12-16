module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ToNNRealUniv

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

def artinLSeriesLocalResolutionData_7 (F : E.LocalLogConditionRLeTopLeData) (i : ℕ) : E.w.W.M.F :=
  if h : i < F.S.r then E.ℛ.fractionRingAlgebraMap (F.e i) F.S.ForAllDataFrameCondition (fun ω => F.X.U ω ⟨i, h⟩) else 0

def tendstoGtCoeff (F : E.LocalLogConditionRLeTopLeData) (j : ℕ) : E.w.W.M.F :=
  boxSum (Finset.range (F.S.r - j)) fun i => artinLSeriesLocalResolutionData_7 F (i + j)

def wt (F : E.LocalLogConditionRLeTopLeData) (j : ℕ) : E.w.W.M.F := tendstoGtCoeff F (j + 1) ⊞₂ (E.A)⁻¹ • F.spanUniv_14

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory

end
