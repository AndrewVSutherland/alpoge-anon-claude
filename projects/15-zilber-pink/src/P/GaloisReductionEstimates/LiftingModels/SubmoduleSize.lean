module
public import P.GaloisPrimeEstimates.DigitExpansions.Submodule
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PointHyperplaneModels.SpectralRepresentations.PowLeCard
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]

theorem submoduleSize_12 {I : Finset MixedAlphabetIndex} {u : W.M.F} (h : RenamingDisjointCondition I u) :
    RadialMetricAction.IdealIndRenameBindData (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) u :=
  (iffStepAddComm (submoduleSize_3 I)).1 h.comapBound

end ZeroFreeHalfPlane
