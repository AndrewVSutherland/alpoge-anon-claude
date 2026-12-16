module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : LocalResolutionData L}

def Zd (F : E.LocalLogConditionRLeTopLeData) (j : Fin F.S.r) : MixedSampleSpace → expIdentity E.w.D (F.S.N j) :=
  fun ω => F.X.X' j ω - LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (F.X.U ω j)

def spanUniv_12 (F : E.LocalLogConditionRLeTopLeData) : E.w.W.M.F :=
  boxSum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • entropyFiltration E.w.W (Zd F j)

def spanUniv_18 (F : E.LocalLogConditionRLeTopLeData) : E.w.W.M.F :=
  boxSum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • entropyFiltration E.w.W (fun ω => F.X.U ω j)

def spanUniv_9 (F : E.LocalLogConditionRLeTopLeData) : E.w.W.M.F :=
  E.A • E.spanUniv (fun j : Fin F.S.r => F.e j) (fun _ => F.S.ForAllDataFrameCondition) (fun j ω => F.X.U ω j)

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2

end
