module

public import P.SzpiroConjecture.LSeriesBounds.SizeRoot
public import P.SzpiroConjecture.NewformLevels.Corollaries

@[expose] public section

namespace Corollaries

open Real

private lemma logIdentity_95 : Nat.log 2 corollariesInProof_65 = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [corollariesInProof_65]

private lemma logIdentityEq : logInProof_42 = 178560 := by
  rw [logInProof_42, logInProof_64, logIdentity_95]

private lemma logLogNonneg_6 {C : ℕ} (hC : C ≤ 200000) (h : WeierstrassCurvePeriodPairCondition_7 C) : WeierstrassCurvePeriodPairCondition_11 := by
  intro W L M f a hΔ hL hM hE hf
  obtain ⟨c, hc1, hc, hP⟩ := h W L M f a hΔ hL hM hE hf
  refine ⟨c, hc1, hc.trans ?_, hP⟩
  have differentiableOnEqExp : 0 ≤ log (2 * (M : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hC' : (C : ℝ) ≤ 200000 := by exact_mod_cast hC
  exact mul_le_mul_of_nonneg_right hC' differentiableOnEqExp

theorem logInProof_91 : WeierstrassCurvePeriodPairCondition_11 :=
  logLogNonneg_6 (by rw [logIdentityEq]; norm_num) logInProof_109

end Corollaries
