module
public import P.RationalPointApproximation.RationalPointSteps.LatStep
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.RationalPointApproximation.BoxShearEstimates.RankFuncCarrier

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A}

theorem IsRat.isRatInProof {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) (ξ : ℝ≥0) :
    IsRat d (ξ • y) (ξ * R) (ξ * B) := by
  refine ⟨hy.fin.smul ξ, by rw [L2Filtration.mulIdentity_2, hy.mean, mul_zero], hy.range.smul ξ, ?_⟩
  have h := d.natAbsEqMul_2 ξ 0 y
  rw [L2Filtration.natAbsEqX] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left hy.ht ξ.2

theorem supportMonomial_7 {z : A.M.F} {R' : ℝ} (h : StepStepConditionCondition z 1 R') : BinaryForms.IsIntegerStepWithin z ⌈R'⌉₊ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have := h.1 a
    simpa using this
  · apply top_unique
    rw [← h.2.1]
    exact z.anti (by have := Nat.le_ceil R'; linarith)
  · apply h.2.2
    have := Nat.le_ceil R'
    push_cast
    linarith

theorem supportMonomialLeDist_2 (hA : d.NumberFieldAlgebraMapCondition 2000) {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) {l : ℝ}
    (hl : 1 ≤ l) :
    ∃ (z : A.M.F) (N : ℕ), A.IsFiniteStepGenerated z ∧ BinaryForms.IsIntegerStepWithin z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.firstMoment| ≤ 2 ∧
      d.D z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := by linarith
  have hy' := ZeroFreeHalfPlane.IsRat.isRatInProof hy l.toNNReal
  rw [Real.coe_toNNReal _ hAlgebraMapNeZero] at hy'
  obtain ⟨z, hf, hm, hD, hd, spanUniv_33, -⟩ := distBound_45 hA hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, supportMonomial_7 hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg hAlgebraMapNeZero (ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases.IsRat.rNonneg hy)
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end ZeroFreeHalfPlane
