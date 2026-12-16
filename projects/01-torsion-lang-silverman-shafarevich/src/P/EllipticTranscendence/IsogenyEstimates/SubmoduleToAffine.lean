import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition
import P.EllipticTranscendence.IsogenyEstimates.Point

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.C

open WeierstrassCurve.Affine IsogenyEstimates.C.AddYEquationTheory

theorem submoduleToAffine : IsogenyEstimates.C.SubmoduleCharZeroCondition_2 := by
  intro submoduleInProof submoduleCharZero _ _ _ _ _ φ l
  have hW : (weierstrassCurveSubmodule l).toAffine.map φ = (weierstrassCurveSubmodule (φ l)).toAffine := by
    ext <;> simp [weierstrassCurveSubmodule, arrIdentity]
  have evalEqOne : ∀ x y : submoduleInProof, (weierstrassCurveSubmodule l).toAffine.Nonsingular x y →
      (weierstrassCurveSubmodule (φ l)).toAffine.Nonsingular (φ x) ((fun _ y => φ y) x y) := by
    intro x y h
    rw [← hW]
    exact ((weierstrassCurveSubmodule l).toAffine.map_nonsingular φ.injective x y).2 h
  have hneg : ∀ x y : submoduleInProof, (fun _ y => φ y) x ((weierstrassCurveSubmodule l).toAffine.negY x y) =
      (weierstrassCurveSubmodule (φ l)).toAffine.negY (φ x) ((fun _ y => φ y) x y) := by
    intro x y
    rw [← hW]
    exact ((weierstrassCurveSubmodule l).toAffine.map_negY φ x y).symm
  have equationInProof : ∀ x1 x2Impl y1Impl y2 : submoduleInProof, (weierstrassCurveSubmodule l).toAffine.Equation x1 y1Impl →
      (weierstrassCurveSubmodule l).toAffine.Equation x2Impl y2 → ¬(x1 = x2Impl ∧ y1Impl = (weierstrassCurveSubmodule l).toAffine.negY x2Impl y2) →
      (weierstrassCurveSubmodule (φ l)).toAffine.slope (φ x1) (φ x2Impl) ((fun _ y => φ y) x1 y1Impl) ((fun _ y => φ y) x2Impl y2) =
        φ ((weierstrassCurveSubmodule l).toAffine.slope x1 x2Impl y1Impl y2) := by
    intro x1 x2Impl y1Impl y2 _ _ _
    rw [← hW]
    exact (weierstrassCurveSubmodule l).toAffine.map_slope φ x1 x2Impl y1Impl y2
  have addXInProof : ∀ x1 x2Impl t : submoduleInProof, φ ((weierstrassCurveSubmodule l).toAffine.addX x1 x2Impl t) =
      (weierstrassCurveSubmodule (φ l)).toAffine.addX (φ x1) (φ x2Impl) (φ t) := by
    intro x1 x2Impl t
    rw [← hW]
    exact ((weierstrassCurveSubmodule l).toAffine.map_addX φ x1 x2Impl t).symm
  have nonsingularInProof_4 : ∀ x1 x2Impl y1Impl t : submoduleInProof,
      (fun _ y => φ y) ((weierstrassCurveSubmodule l).toAffine.addX x1 x2Impl t) ((weierstrassCurveSubmodule l).toAffine.addY x1 x2Impl y1Impl t) =
        (weierstrassCurveSubmodule (φ l)).toAffine.addY (φ x1) (φ x2Impl) ((fun _ y => φ y) x1 y1Impl) (φ t) := by
    intro x1 x2Impl y1Impl t
    rw [← hW]
    exact ((weierstrassCurveSubmodule l).toAffine.map_addY φ x1 y1Impl x2Impl t).symm
  have injectiveInProof_275 : ∀ x : submoduleInProof, Function.Injective ((fun _ y => φ y) x) := fun _ => φ.injective
  refine ⟨AddMonoidHom.mk' (pointInProof φ (fun _ y => φ y) evalEqOne)
      (pointIdentity_2 φ (fun _ y => φ y) φ evalEqOne hneg φ.injective injectiveInProof_275 equationInProof addXInProof nonsingularInProof_4),
    injectivePoint φ (fun _ y => φ y) evalEqOne φ.injective injectiveInProof_275, fun x y h => ⟨evalEqOne x y h, rfl⟩⟩

end IsogenyEstimates.C
