module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {K : Type} [Field K] (W : GaussianGeometry K)

def toExtLeMatrix (B : FamElimInrDepNilData) (ϱ : ℝ≥0) (y : W.M.F) : W.M.F := (y ⊞₂ ϱ • B.top W) ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W

end ArtinLSeries.GaloisConjugateShifts
