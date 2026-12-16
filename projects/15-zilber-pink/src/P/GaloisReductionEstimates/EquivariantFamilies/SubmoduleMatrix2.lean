module
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
import P.GaloisReductionEstimates.EquivariantFamilies.MatrixDerivationCondition
import P.GaloisReductionEstimates.EquivariantFamilies.ZilberPinkHeightsIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (A : ArithmeticGaussianGeometry)

def submoduleMatrix_14 {Γ : Type} (Z : MixedSampleSpace → Γ) : Set A.M.F := {x | IsFixedByStabilizer Z x ∧ x.firstMoment = 0}

theorem submoduleMatrix_19 {Γ : Type} (Z : MixedSampleSpace → Γ) : SmulBoxSpanDisjointUnionRightData (submoduleMatrix_14 A Z) := by
  refine ⟨⟨MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z, L2Filtration.valueEqZero_6⟩, fun c x hx => ⟨ENNRealIsDenseTheory.submoduleMatrix_7 hx.1 c, ?_⟩,
    fun x hx y hy => ⟨ENNRealIsDenseTheory.submoduleMatrixGt hx.1 hy.1, ?_⟩⟩
  · rw [L2Filtration.mulIdentity_2, hx.2, mul_zero]
  · rw [L2Filtration.addIdentity, hx.2, hy.2, add_zero]

theorem distIdentity_18 {κ : Type} [Fintype κ] {Γ : κ → Type} {submoduleExpIdentity_31 : ∀ k, MixedSampleSpace → Γ k} (hX : MutuallyIndependent submoduleExpIdentity_31)
    {x x' : κ → A.M.F} (hx : ∀ k, x k ∈ submoduleMatrix_14 A (submoduleExpIdentity_31 k)) (hx' : ∀ k, x' k ∈ submoduleMatrix_14 A (submoduleExpIdentity_31 k)) :
    dist (boxSum Finset.univ x) (boxSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      boxSum Finset.univ x ⊞₂ boxSum Finset.univ x' = boxSum Finset.univ fun k => x k ⊞₂ x' k := by
  obtain ⟨-, hd, -, hb⟩ := matrixConditionEqDist (W := A.toGaussianGeometry) (Z' := fun _ : MixedSampleSpace => ()) hX
    (AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules hX.1)) (fun k => submoduleMatrix_19 A (submoduleExpIdentity_31 k))
    (fun k y hy => ⟨matrixCondition_2 hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _)
  refine ⟨?_, hb⟩
  simpa using hd

end ZeroFreeHalfPlane
