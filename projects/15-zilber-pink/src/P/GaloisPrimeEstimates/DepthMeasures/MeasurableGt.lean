module
public import P.GaloisPrimeEstimates.DepthMeasures.MatrixEqCard

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
namespace IndicatorUnionOfDisjointIocTheory

theorem oneBound_47 (A α : ℕ) (x : ℝ) : matrixEqCard A α x ≤ 1 := min_le_left _ _

theorem valueEqZero_98 (A α : ℕ) : matrixEqCard A α 0 = 0 := by
  unfold matrixEqCard
  rw [mul_zero, zero_sub, max_eq_right (by have : (0 : ℝ) ≤ α := Nat.cast_nonneg α; linarith), min_eq_right zero_le_one]

theorem measurableGt_12 (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable fun μ => matrixEqCard A α (φ μ) := by
  unfold matrixEqCard
  exact measurable_const.min (((measurable_const.mul hφ).sub measurable_const).max measurable_const)

end IndicatorUnionOfDisjointIocTheory
end ZeroFreeHalfPlane
