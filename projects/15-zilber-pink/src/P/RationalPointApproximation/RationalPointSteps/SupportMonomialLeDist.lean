module
public import P.RationalPointApproximation.RationalPointSteps.DistBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.RationalPointApproximation.BoxShearEstimates.RankFuncCarrier

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsRat.isRatInProof {w : PairMemDomUpperData L} {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) (ξ : ℝ≥0) :
    w.IsRat (ξ • y) (ξ * R) (ξ * B) := by
  exact hy.smul ξ

theorem supportMonomial_7 {w : PairMemDomUpperData L} {z : w.W.M.F} {R' : ℝ} (h : StepStepConditionCondition z 1 R') : BinaryForms.IsIntegerStepWithin z ⌈R'⌉₊ := by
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

theorem supportMonomialLeDist_2 (w : PairMemDomUpperData L) {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) {l : ℝ} (hl : 1 ≤ l) :
    ∃ (z : w.W.M.F) (N : ℕ), w.RangeStepCondition z ∧ BinaryForms.IsIntegerStepWithin z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.firstMoment| ≤ 2 ∧
      w.heightImpl z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := by linarith
  have hR0Impl : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 := hy.range.1
    have h2 := hy.range.2 (-R) (by linarith)
    rw [h1] at h2
    have h3 := congrArg (FiniteMassSubmoduleSystem.rank (M := w.W.M)) h2
    rw [FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, w.W.mass] at h3
    simp at h3
  have hy' := IsRat.isRatInProof hy l.toNNReal
  rw [Real.coe_toNNReal _ hAlgebraMapNeZero] at hy'
  obtain ⟨z, hf, hm, hD, hd, spanUniv_33, -⟩ := distBound_45 w hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, supportMonomial_7 hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg hAlgebraMapNeZero hR0Impl
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
