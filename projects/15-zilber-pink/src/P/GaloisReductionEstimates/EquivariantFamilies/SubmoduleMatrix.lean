module
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisReductionEstimates.LiftingModels.Height
import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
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
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

def submoduleMatrix_14 {Γ : Type} (Z : MixedSampleSpace → Γ) : Set h.W.M.F := {x | IsFixedByStabilizer Z x ∧ IsPolarToInvariants x}

theorem submoduleMatrix_19 {Γ : Type} (Z : MixedSampleSpace → Γ) : SmulBoxSpanDisjointUnionRightData (submoduleMatrix_14 h Z) := by
  refine ⟨⟨MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z, IndepIsDenseTheory.matrixCondition_3⟩, fun c x hx => ⟨ENNRealIsDenseTheory.submoduleMatrix_7 hx.1 c,
    h.isClosedMatrixCondition.2.2 c x hx.2⟩, fun x hx y hy => ⟨ENNRealIsDenseTheory.submoduleMatrixGt hx.1 hy.1, h.isClosedMatrixCondition.2.1 x y hx.2 hy.2⟩⟩

theorem distIdentity_18 {κ : Type} [Fintype κ] {Γ : κ → Type} {submoduleExpIdentity_31 : ∀ k, MixedSampleSpace → Γ k} (hX : MutuallyIndependent submoduleExpIdentity_31)
    {x x' : κ → h.W.M.F} (hx : ∀ k, x k ∈ submoduleMatrix_14 h (submoduleExpIdentity_31 k)) (hx' : ∀ k, x' k ∈ submoduleMatrix_14 h (submoduleExpIdentity_31 k)) :
    dist (boxSum Finset.univ x) (boxSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      boxSum Finset.univ x ⊞₂ boxSum Finset.univ x' = boxSum Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.isDense
  obtain ⟨-, hd, -, hb⟩ := matrixConditionEqDist (W := h.W) (Z' := fun _ : MixedSampleSpace => ()) hX
    (AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules hX.1)) (fun k => submoduleMatrix_19 h (submoduleExpIdentity_31 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _)
  refine ⟨?_, hb⟩
  simpa using hd

end ZeroFreeHalfPlane.Field.QuantitativeImpl
