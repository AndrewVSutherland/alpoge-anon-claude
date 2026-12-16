module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.ComputableJumpCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open Polynomial AbcStatement

theorem leadingCoeffHmonic : NumberFieldAevalCondition := by
  intro F L _ _ _ _ _ P n b ρ hP hn hb hρ
  set Q := P * C P.leadingCoeff⁻¹ with hQ
  have hmonic : Q.Monic := monic_mul_leadingCoeff_inv hP
  have oneLeExpExp : aeval ρ Q = 0 := by rw [hQ, map_mul, hρ, zero_mul]
  have hb0Impl : 0 ≤ b := (valueNonneg_2 _).trans (hb 0)
  have hcoeff (i : ℕ) : ht (Q.coeff i) ≤ 2 * b := by
    rw [hQ, coeff_mul_C]
    calc ht (P.coeff i * P.leadingCoeff⁻¹) ≤ ht (P.coeff i) + ht P.leadingCoeff⁻¹ := mulLeAdd_2 _ _
      _ ≤ b + b := by rw [unfoldLogHeightEq]; exact add_le_add (hb i) (hb _)
      _ = 2 * b := by ring
  have hsum : rangeNatDegree_4 Q ≤ (n + 1) * (2 * b) := by
    calc rangeNatDegree_4 Q ≤ ∑ _i ∈ Finset.range (Q.natDegree + 1), 2 * b :=
          Finset.sum_le_sum fun i _ ↦ hcoeff i
      _ = (Q.natDegree + 1) * (2 * b) := by simp
      _ ≤ (n + 1) * (2 * b) := by
          gcongr
          rw [hQ, natDegree_mul_leadingCoeff_inv _ hP]
          exact_mod_cast hn
  have differentiableOnEqExp : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  calc ht ρ ≤ rangeNatDegree_4 Q + Real.log 2 := logBound_60 hmonic oneLeExpExp
    _ ≤ 2 * (n + 1) * b + 1 := by linarith

end Corollaries.EffectiveNumberFieldBounds
