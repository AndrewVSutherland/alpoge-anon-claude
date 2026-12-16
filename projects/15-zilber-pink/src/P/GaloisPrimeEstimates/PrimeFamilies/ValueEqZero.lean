module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

theorem oneBound_49 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : elimEqMatrix j I m μ ≤ 1 := by
  unfold elimEqMatrix
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator, hμ]
  · simp

theorem measurableConditionCone {j n : ℕ} (hjn : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : MeasurableCondition n (elimEqMatrix j I) := by
  refine ⟨fun m => ?_, ⟨1, oneBound_49 j I⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold elimEqMatrix
    split_ifs
    · exact measurable_one.indicator hI
    · exact measurable_const
  · unfold elimEqMatrix
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | simp
  · simp only [elimEqMatrix, ite_eq_right_iff]
    intro h
    omega

theorem valueEqZero_182 (I : Set ℝ) : elimEqMatrix 0 I = 0 := by
  funext m
  simp [elimEqMatrix]

end ZeroFreeHalfPlane
