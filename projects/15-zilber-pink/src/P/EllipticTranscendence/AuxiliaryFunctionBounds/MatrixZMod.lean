import Mathlib
import P.EllipticTranscendence.AuxiliaryFunctionBounds.DegreeOfLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthAbsImLeNormTheory

open IsogenyEstimates.TranscendenceMethod

theorem matrixZModEqPow_7 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    A.matrixZMod ℓ * periodPair_4 ℓ / A.charpolyCarrier ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.matrixZMod, A.charpolyCarrier, periodPair_4, endInProof_3]
  push_cast
  field_simp
  ring

theorem matrixZModEqPow_6 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    2 * A.matrixZMod ℓ * periodPair_4 ℓ / A.charpolyCarrier ℓ = 4 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.matrixZMod, A.charpolyCarrier, periodPair_4, endInProof_3]
  push_cast
  field_simp
  ring

theorem matrixZModEqPow_4 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    3 * A.matrixZMod ℓ * periodPair_4 ℓ / A.charpolyCarrier ℓ = 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.matrixZMod, A.charpolyCarrier, periodPair_4, endInProof_3]
  push_cast
  field_simp
  ring

theorem matrixZModEqPow_3 (ℓ : ℕ) : A.matrixZMod ℓ * periodPair_4 ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := by
  simp only [A.matrixZMod, periodPair_4, endInProof_3]
  push_cast
  ring

end IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthAbsImLeNormTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthAbsImLeNormTheory

theorem oneLePow_24 : IsogenyEstimates.TranscendenceMethod.A.OddMatrixZModCondition := by
  intro ℓ hℓ
  have h1 : 1 ≤ ℓ := by omega
  refine ⟨2 * (2 * 10 ^ 5 * ℓ ^ 23) + 1, ⟨2 * 10 ^ 5 * ℓ ^ 23, rfl⟩, ?_, ?_⟩
  · rw [matrixZModEqPow_6 ℓ h1]
    push_cast
    linarith
  · rw [matrixZModEqPow_4 ℓ h1]
    push_cast
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by exact_mod_cast h1)
    nlinarith

theorem matrixZMod_35 : IsogenyEstimates.TranscendenceMethod.A.MatrixZModCondition_7 := by
  intro ℓ n1 hℓ hn1
  have h1 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hL0Impl : (0 : ℝ) < (ℓ : ℝ) := by linarith
  rw [matrixZModEqPow_4 ℓ h1] at hn1
  set q : ℝ := A.matrixZMod ℓ * periodPair_4 ℓ with hq
  have hqe : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := matrixZModEqPow_3 ℓ
  have hq1Impl : 6 ≤ q := by
    rw [hqe]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hbase : 4 * A.M1Impl ℓ / A.inlEqOne ℓ = Real.exp (Real.log 4 + 7 / 2 * q) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), A.M1Impl, A.inlEqOne, mul_div_assoc, ← Real.exp_sub]
    congr 2
    rw [hq]
    ring
  rw [hbase, ← Real.exp_nat_mul]
  have h2 : (2 : ℝ) ^ (periodPair_4 ℓ * endInProof_3 ℓ ^ 4) = Real.exp ((periodPair_4 ℓ * endInProof_3 ℓ ^ 4 : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2, Real.exp_lt_exp]
  have hLogEqBy_4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hLogIdentity_3 := Real.log_two_gt_d9
  have hT : ((periodPair_4 ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [periodPair_4, endInProof_3]
    push_cast
    ring
  have hD : ((endInProof_3 ℓ : ℕ) : ℝ) ^ 4 = (ℓ : ℝ) ^ 56 := by
    simp only [endInProof_3]
    push_cast
    ring
  push_cast
  rw [hT, hD]
  have hn0Impl : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hA : Real.log 4 + 7 / 2 * q ≤ 4 * q := by linarith
  have hA0Impl : 0 ≤ Real.log 4 + 7 / 2 * q := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  set L := (ℓ : ℝ) with hLdef
  have hPowIdentity_555 : 0 < L ^ 28 := by positivity
  have hPowIdentity_430 : 0 < L ^ 53 := by positivity
  have hL3 : (46000 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have key : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q) ≤
      (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) := by
    have hLeTransIdentity_3 : (n1 : ℝ) ≤ 6 * 10 ^ 5 * L ^ 23 := by linarith
    have e1 : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) ≤ (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) :=
      mul_le_mul_of_nonneg_left hLeTransIdentity_3 (by positivity)
    rw [← hqe]
    calc (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q)
        ≤ ((4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23)) * (Real.log 4 + 7 / 2 * q) :=
          mul_le_mul_of_nonneg_right e1 hA0Impl
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  refine lt_of_le_of_lt key ?_
  have e2 : (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) =
      (2 * 10 ^ 5 * L ^ 28) * (192 * 10 ^ 10 * L ^ 53) := by ring
  have e3Impl : 2 * 10 ^ 5 * L ^ 28 * L ^ 56 * Real.log 2 =
      (2 * 10 ^ 5 * L ^ 28) * (L ^ 53 * L ^ 3 * Real.log 2) := by ring
  rw [e2, e3Impl]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have : L ^ 53 * (46000 : ℝ) ^ 3 * 0.6931471803 ≤ L ^ 53 * L ^ 3 * Real.log 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hL3 hPowIdentity_430.le) hLogIdentity_3.le (by norm_num) (by positivity)
  nlinarith

end IsogenyEstimates.TranscendenceMethod
