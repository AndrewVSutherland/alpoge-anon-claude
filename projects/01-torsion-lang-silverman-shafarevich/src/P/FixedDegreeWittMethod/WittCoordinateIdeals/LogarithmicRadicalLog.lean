import P.FixedDegreeWittMethod.WittCoordinateIdeals.FactorialConditionCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht logarithmicRadical)

private theorem logNonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem logarithmicRadicalLog : NumberFieldLogarithmicRadical_2 := by
  intro F _ _ n x₀ Y hY0Impl hvImpl
  have hS : 0 ≤ logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (abcStatementNonneg x₀) (div_nonneg (logNonneg F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold integralIdentityCoeffIdentity cfInProof
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end Arithmetic.FixedDegree
