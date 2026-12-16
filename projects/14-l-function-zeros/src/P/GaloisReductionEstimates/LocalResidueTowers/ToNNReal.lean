module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : LocalResolutionData L}

def spanUniv_19 (F : E.LocalLogConditionRLeTopLeData) : E.w.W.M.F :=
  boxSum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • entropyFiltration E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

def spanUniv_20 (F : E.LocalLogConditionRLeTopLeData) {m : ℕ} (C : MixedSampleSpace → Fin m) : E.w.W.M.F :=
  (boxSum Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • entropyFiltration E.w.W (F.X.H j)) ⊞₂
    (F.σ 0).toNNReal • entropyFiltration E.w.W C

def toNNRealInProof_17 (F : E.LocalLogConditionRLeTopLeData) : E.w.W.M.F := F.univErase_2 ⊞₂ (F.σ 0).toNNReal • entropyFiltration E.w.W F.X.A

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2

end
