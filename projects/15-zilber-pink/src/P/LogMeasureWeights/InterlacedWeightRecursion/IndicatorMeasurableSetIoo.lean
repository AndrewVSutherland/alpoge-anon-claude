module
public import P.LogMeasureWeights.ConePointApproximation.SpanRangeElim
public import P.LogMeasureWeights.InterlacedWeightRecursion.AbsAddLeMeasurableCoeNnrealReal
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.CharZeroIrreducibleCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules ZeroFreeHalfPlane.Cone

variable {p n : ℕ} {A C : ℕ → ℝ → ℝ≥0}

theorem powBoundInProof_312 {u τ t δ μ B P : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht0Impl : 0 ≤ t) (hTBound_7 : t ≤ τ)
    (he : τ - t ≤ δ * μ) (hValueNonneg : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμ : μ ≤ P) (hμ0 : 0 ≤ μ) (hBBound_12 : τ ≤ B) :
    (t - u * t - τ) ^ 2 + (u * t) ^ 2 ≤ 2 * u ^ 2 * τ ^ 2 + δ * (2 * P * B + P ^ 2) := by
  have he0 : 0 ≤ τ - t := by linarith
  have hut : u * t ≤ u * τ := mul_le_mul_of_nonneg_left hTBound_7 hu
  have hMulEqMulNonneg_43 : 0 ≤ u * t := mul_nonneg hu ht0Impl
  have inlInProof_57 : 0 ≤ τ := by linarith
  have h1 : (t - u * t - τ) ^ 2 ≤ ((τ - t) + u * τ) ^ 2 := by
    have e : (t - u * t - τ) ^ 2 = ((τ - t) + u * t) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (u * t) ^ 2 ≤ (u * τ) ^ 2 := pow_le_pow_left₀ hMulEqMulNonneg_43 hut 2
  have hP0 : 0 ≤ P := by linarith
  have hEqnEqBy : τ - t ≤ δ * P := he.trans (mul_le_mul_of_nonneg_left hμ hValueNonneg)
  have h3 : (τ - t) ^ 2 ≤ δ * P ^ 2 := by
    have h : (τ - t) ^ 2 ≤ (δ * P) ^ 2 := pow_le_pow_left₀ he0 hEqnEqBy 2
    have h' : δ * δ ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg P)]
  have huB : u * τ ≤ B := by nlinarith
  have h4 : (τ - t) * (u * τ) ≤ (δ * P) * B := mul_le_mul hEqnEqBy huB (by positivity) (by positivity)
  nlinarith [h1, h2, h3, h4]

theorem powGt_14 {f : ℝ → ℝ} (hf : AeOfAllMinLtIffTheory.MeasurableCondition_2 f) : AeOfAllMinLtIffTheory.MeasurableCondition_2 (fun μ => f μ ^ 2) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.pow_const 2, B ^ 2, fun μ => ?_⟩
  calc |f μ ^ 2| = |f μ| ^ 2 := abs_pow _ _
    _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB μ) 2

theorem measurableConditionGtAdd_2 (hA : MeasurableCondition n A) (hC : MeasurableCondition n C)
    (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {t : ℕ → ℝ → ℝ≥0} (htm : ∀ m, Measurable (t m))
    (htle : ∀ m μ, t m μ ≤ A m μ - C m μ) (hValueEqZero_49 : ∀ m μ, μ ∉ windowRange p → t m μ = 0) (subIff_4 : ∀ m, n ≤ m → t m = 0)
    {s : ℝ≥0} (hs : s ≤ 1) : MeasurableCondition n (fun m μ => C m μ + s * t m μ) := by
  obtain ⟨hCm, ⟨PrimeMatrixCondition, hBC⟩, arithmeticSubmoduleMatrix_87, hCz⟩ := hC
  obtain ⟨-, ⟨fMemTop, hBA⟩, -, -⟩ := hA
  refine ⟨fun m => (hCm m).add (measurable_const.mul (htm m)), ⟨PrimeMatrixCondition + fMemTop, fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · exact add_le_add (hBC m μ)
      ((mul_le_of_le_one_left zero_le hs).trans ((htle m μ).trans (tsub_le_self.trans (hBA m μ))))
  · by_cases hμ : μ ∈ windowRange p
    · calc C (m + 1) μ + s * t (m + 1) μ ≤ C (m + 1) μ + t (m + 1) μ :=
            add_le_add le_rfl (mul_le_of_le_one_left zero_le hs)
        _ ≤ C (m + 1) μ + (A (m + 1) μ - C (m + 1) μ) := add_le_add le_rfl (htle _ _)
        _ = A (m + 1) μ := add_tsub_cancel_of_le (hAC (m + 1) μ hμ).1
        _ ≤ C m μ := (hAC m μ hμ).2
        _ ≤ C m μ + s * t m μ := le_self_add
    · simp only [hValueEqZero_49 _ _ hμ, mul_zero, add_zero]
      exact arithmeticSubmoduleMatrix_87 m μ
  · funext μ
    simp [hCz m hm, subIff_4 m hm]

theorem measurableConditionGt {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {b : ℝ≥0}
    (hb : ∀ μ, γ μ ≤ b) : MeasurableCondition n (coneInProof_2 j γ) := by
  refine ⟨fun i => ?_, ⟨b, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold coneInProof_2
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold coneInProof_2
    split_ifs
    · exact hb μ
    · simp
  · unfold coneInProof_2
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · simp
    · simp
  · unfold coneInProof_2
    simp [show ¬ i < j by omega]

theorem indicatorMeasurableSetIoo [Fact p.Prime] {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (i : ℕ) : IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator ZeroFreeHalfPlane.Cone.measurableSetInProof, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ windowRange p
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, hB i μ]
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

end ZeroFreeHalfPlane.CharZeroIrreducibleCondition
