module
public import P.SzpiroConjecture.LSeriesBounds.SizeRoot
public import P.SzpiroConjecture.ModularParametrization.MaxMaxEqLeft
public import P.SzpiroConjecture.ModularParametrization.LogCondition
public import P.SzpiroConjecture.ManinConstantBounds.PowerSeriesCoeff
public import P.SzpiroConjecture.ModularParametrization.IsCompactClosedBallMetric
public import P.SzpiroConjecture.ModularParametrization.CountableCountableIUnion
public import P.SzpiroConjecture.ModularParametrization.ExpExpPos
public import P.SzpiroConjecture.ModularParametrization.HcardCard

@[expose] public section

namespace Corollaries

open AbcStatement Real

private lemma logIdentity_95 : Nat.log 2 corollariesInProof_65 = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [corollariesInProof_65]

private lemma logIdentityEq_2 : logInProof_64 corollariesInProof_65 = 186 := by
  rw [logInProof_64, logIdentity_95]

theorem logHcardCard : InjectiveCountableCondition_3 := by
  have hC : 1 ≤ corollariesInProof_65 := by norm_num [corollariesInProof_65]
  have hCoeffInProof_12 : InjectiveCountableCondition_4 (logInProof_64 corollariesInProof_65) :=
    maxMaxEqLeft corollariesInProof_65 hC expExpPos hcardCard_4
      powerSeriesCoeff_3 isCompactClosedBallMetric countableCountableIUnion logCondition_9
  intro M w hM hw hinv m γ hγ
  have h := hCoeffInProof_12 M w hM hw hinv m γ hγ
  rw [logIdentityEq_2] at h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have differentiableOnEqExp : 0 ≤ log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ (M : ℝ) ^ 2 * log (2 * M) := mul_nonneg (by positivity) differentiableOnEqExp
  have : ((186 : ℕ) : ℝ) * (M : ℝ) ^ 2 * log (2 * M) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hsq
  linarith

end Corollaries
