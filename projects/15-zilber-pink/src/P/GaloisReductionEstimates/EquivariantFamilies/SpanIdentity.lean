module
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisReductionEstimates.LiftingModels.Height
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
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
variable {κ : Type} [Fintype κ] {Γ : κ → Type} {submoduleExpIdentity_31 : ∀ k, MixedSampleSpace → Γ k}

namespace ToExtLocTheory

theorem submoduleMatrixMatrixCondition {Γ' : Type} (Z : MixedSampleSpace → Γ') : SmulBoxSpanDisjointUnionRightData {x : h.W.M.F | IsFixedByStabilizer Z x ∧ IsPolarToInvariants x} := by
  refine ⟨⟨MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z, ?_⟩, fun c x hx => ⟨ENNRealIsDenseTheory.submoduleMatrix_7 hx.1 c, hx.2.smul c⟩,
    fun x hx y hy => ⟨ENNRealIsDenseTheory.submoduleMatrixGt hx.1 hy.1, h.toExt.isClosedMatrixCondition.2.1 x y hx.2 hy.2⟩⟩
  exact (matrixConditionIffPolynomialIff (0 : h.W.M.F)).2 (by simpa using (h.toExt.polynomialIffIdentity_3 0 0 0 1).2.2.1)

theorem distIdentity_114 (hX : MutuallyIndependent submoduleExpIdentity_31) {x x' : κ → h.W.M.F} (hx : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (x k) ∧ IsPolarToInvariants (x k))
    (hx' : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (x' k) ∧ IsPolarToInvariants (x' k)) :
    dist (boxSum Finset.univ x) (boxSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      boxSum Finset.univ x ⊞₂ boxSum Finset.univ x' = boxSum Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.toExt.isDense
  obtain ⟨-, hd, -, hb⟩ := matrixConditionEqDist (W := h.W) (Z' := fun _ : MixedSampleSpace => ()) hX
    (AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules hX.1)) (fun k => submoduleMatrixMatrixCondition h (submoduleExpIdentity_31 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _)
  exact ⟨by simpa using hd, hb⟩

end ToExtLocTheory

open ToExtLocTheory

theorem spanIdentity_54 (hX : MutuallyIndependent submoduleExpIdentity_31) (a b : κ → h.W.M.F) (ha : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (a k) ∧ IsPolarToInvariants (a k))
    (hb : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (b k) ∧ IsPolarToInvariants (b k)) :
    boxSum Finset.univ a ⊞₂ boxSum Finset.univ b = boxSum Finset.univ fun k => a k ⊞₂ b k := by
  exact (distIdentity_114 h hX ha hb).2

theorem distIdentity_25 (hX : MutuallyIndependent submoduleExpIdentity_31) (x x' : κ → h.W.M.F) (hx : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (x k) ∧ IsPolarToInvariants (x k))
    (hx' : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (x' k) ∧ IsPolarToInvariants (x' k)) :
    dist (boxSum Finset.univ x) (boxSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (distIdentity_114 h hX hx hx').1

theorem spanIdentity_11 {Δ : κ → Type} {V : ∀ k, MixedSampleSpace → Δ k} (hV : MutuallyIndependent V) (hL : ∀ k, Loc (V k)) :
    boxSum Finset.univ (fun k => entropyFiltration h.W (V k)) = entropyFiltration h.W (fun ω k => V k ω) := by
  rw [← yIdentity h.W hV hL]
  simp [normLeBoundedContinuousFunction]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
