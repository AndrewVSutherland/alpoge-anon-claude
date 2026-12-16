module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.StepBound
import P.Framework.SubmoduleSystems.FiniteMassSystems.MonotoneIdIInfCongr
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace SqrtOneTopUniqueTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem heightBound_3 {y : h.W.M.F} {R R' δ : ℝ} {I : Finset MixedAlphabetIndex} (hδ : 0 < δ) (hy : h.RangeStepCondition y)
    (hR : StepCondition y R) (hR' : R + 2 * δ ≤ R') (hI : RenamingDisjointCondition I y) :
    ∃ w : h.W.M.F, h.RangeStepCondition w ∧ StepLogCondition w δ R' ∧ RenamingDisjointCondition I w ∧ h.heightImpl w ≤ h.heightImpl y ∧ dist w y ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := h.mulIdentity_24 hy hδ
  have hm : totalRank (h.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass
  have hW : y.LowStepFtopData R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hR.1] at e
    exact top_unique e, hR.2⟩
  have hM := L2Filtration.inlBoundNatAbs hδ hW hθ
  have hfin : h.RangeStepCondition ((y.discretize δ θ hδ).shift (-θ)) := by
    simpa using h.natAbsInProof_4 1 (-θ) (h.inlBound_3 hδ hy)
  refine ⟨(y.discretize δ θ hδ).shift (-θ), hfin, hM.lowNegLeNeg hR', ?_, ?_, ?_⟩
  · intro g I' hg hd
    have e := hI g I' hg hd
    rw [h.W.arithmeticActionLeftMulMatrix] at e ⊢
    rw [h.W.natAbsIdentity_3]
    congr 1
    ext1
    funext a
    rw [h.W.stepEqAct, L2Filtration.inlBoundEqStep, ← h.W.stepEqAct, e]
  · have e := h.heightIdentity_4 1 (-θ) (y.discretize δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hle
  · have d1 := AemeasurableMeasurableFstTheory.distLeMul_22 (y.discretize δ θ hδ) (-θ) 0
    have d2 := L2Filtration.distLeMul hδ y (θ := θ)
    rw [L2Filtration.natAbsEqX, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle ((y.discretize δ θ hδ).shift (-θ)) (y.discretize δ θ hδ) y
    rw [dist_comm (y.discretize δ θ hδ) y] at this
    have hIcoMembership : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith

end SqrtOneTopUniqueTheory

end ZeroFreeHalfPlane.Field
