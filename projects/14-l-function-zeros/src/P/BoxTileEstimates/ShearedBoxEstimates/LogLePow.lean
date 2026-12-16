module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.TsubTsubLeInrApplyTheory

theorem addLeLog_14 {T G N : ℝ} (a : ℕ) (hT : 100 ≤ T) (hG : T ^ (a + 8) ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * T) :
    2 * (N * (G + 2)) ≤ G ^ 2 ∧
    N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹) ≤ G ^ 4 ∧
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹)) / ((T ^ (a + 3))⁻¹) ^ 3 ≤ G ^ 20 ∧
    20 * N * (T ^ (a + 3))⁻¹ ≤ (T ^ a)⁻¹ / 2 := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have inlInr : 0 ≤ N := by linarith
  have hTT : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT hT0Impl.le
      _ = T ^ 2 := by ring
  have hT2Impl : 10 ^ 4 ≤ T ^ 2 := by linarith
  have hPowEqPowLePowRight_50 : 100 * T ^ 2 ≤ T ^ 3 := by
    calc 100 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hT (pow_nonneg hT0Impl.le 2)
      _ = T ^ 3 := by ring
  have coefficientNormMvPolynomial : 10 ^ 4 * T ≤ T ^ 3 := by linarith
  have coefficientNormInProof_3 : 10 ^ 4 * T ^ 3 ≤ T ^ 5 := by
    calc 10 ^ 4 * T ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_right hT2Impl (pow_nonneg hT0Impl.le 3)
      _ = T ^ 5 := by ring
  have hPowIdentity_717 : 10 ^ 6 * T ^ 2 ≤ T ^ 5 := by linarith
  have ht1Impl : 1 ≤ T ^ (a + 3) := one_le_pow₀ coefficientNormInProof
  have ht0Impl : 0 < T ^ (a + 3) := by linarith
  have evalRingHomInProof_6 : T ^ (a + 3) * T ^ 5 ≤ G := by
    calc T ^ (a + 3) * T ^ 5 = T ^ (a + 8) := by ring
      _ ≤ G := hG
  have hPowEqOneLePow_95 : 1 ≤ T ^ 5 := one_le_pow₀ coefficientNormInProof
  have mvPolynomialInProof_45 : T ^ 5 ≤ G := le_trans (le_mul_of_one_le_left (pow_nonneg hT0Impl.le 5) ht1Impl) evalRingHomInProof_6
  have hPowEqLeTrans_95 : T ^ (a + 3) ≤ G := le_trans (le_mul_of_one_le_right ht0Impl.le hPowEqOneLePow_95) evalRingHomInProof_6
  have hPowIdentity_856 : 8 * T ≤ T ^ 5 := by linarith
  have hPowEqBy_421 : 8 * T * T ^ (a + 3) ≤ G := by
    calc 8 * T * T ^ (a + 3) = T ^ (a + 3) * (8 * T) := by ring
      _ ≤ T ^ (a + 3) * T ^ 5 := mul_le_mul_of_nonneg_left hPowIdentity_856 ht0Impl.le
      _ ≤ G := evalRingHomInProof_6
  have hG0Impl : 0 < G := by linarith
  have hExpIdentity_62 : 8 * T ≤ G := by linarith
  have hS : N * (G + 2) ≤ 4 * T * G := by
    calc N * (G + 2) ≤ (2 * T) * (2 * G) := mul_le_mul hN (by linarith) (by linarith) (by linarith)
      _ = 4 * T * G := by ring
  have hS0 : 0 ≤ N * (G + 2) := mul_nonneg inlInr (by linarith)
  have hS1 : 1 ≤ N * (G + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have r1 : 2 * (N * (G + 2)) ≤ G ^ 2 := by
    have : 8 * T * G ≤ G * G := mul_le_mul_of_nonneg_right hExpIdentity_62 hG0Impl.le
    nlinarith
  set X : ℝ := 2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹ with hAlgebraMapEqEval
  have hXe : X = 2 * (N * (G + 2)) * T ^ (a + 3) := by rw [hAlgebraMapEqEval, div_inv_eq_mul]
  have hX1 : 1 ≤ X := by
    rw [hXe]
    exact one_le_mul_of_one_le_of_one_le (by linarith) ht1Impl
  have hMvPolynomialEqDegree : X ≤ G ^ 2 := by
    rw [hXe]
    calc 2 * (N * (G + 2)) * T ^ (a + 3) ≤ 2 * (4 * T * G) * T ^ (a + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) ht0Impl.le
      _ = G * (8 * T * T ^ (a + 3)) := by ring
      _ ≤ G * G := mul_le_mul_of_nonneg_left hPowEqBy_421 hG0Impl.le
      _ = G ^ 2 := by ring
  have hL : Real.log X ≤ G ^ 2 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hL0Impl : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hScEqMulNonneg : 0 ≤ 2 * T * (4 * T * G) := by
    have := mul_pos (mul_pos hT0Impl hT0Impl) hG0Impl
    nlinarith
  have hNS : N * (N * (G + 2)) ≤ 2 * T * (4 * T * G) := mul_le_mul hN hS hS0 (by linarith)
  have hB : 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 / 2 := by
    have mvPolynomialInProof := mul_le_mul hNS hL hL0Impl hScEqMulNonneg
    have k1Impl : 2000 * N * (N * (G + 2)) * Real.log X = 2000 * (N * (N * (G + 2)) * Real.log X) := by ring
    have k2Impl : 32000 * T ^ 2 ≤ G := by linarith
    have k3 : 2000 * ((2 * T * (4 * T * G)) * G ^ 2) = (32000 * T ^ 2) * G ^ 3 / 2 := by ring
    have k4 : (32000 * T ^ 2) * G ^ 3 ≤ G * G ^ 3 := mul_le_mul_of_nonneg_right k2Impl (pow_nonneg hG0Impl.le 3)
    have k5 : G * G ^ 3 = G ^ 4 := by ring
    linarith
  have hA : N * G ≤ G ^ 4 / 2 := by
    have k1Impl : N * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) hG0Impl.le
    have k2Impl : 2 ≤ G * G := by nlinarith
    have k3 : G * G * 2 ≤ G * G * (G * G) := mul_le_mul_of_nonneg_left k2Impl (by positivity)
    nlinarith
  have r2 : N * G + 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 := by linarith
  refine ⟨r1, r2, ?_, ?_⟩
  · have hD0 : 0 ≤ N * G + 2000 * N * (N * (G + 2)) * Real.log X :=
      add_nonneg (mul_nonneg inlInr hG0Impl.le) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) inlInr) hS0) hL0Impl)
    have a1 : 8 * (N * (G + 2)) ≤ 8 * G ^ 2 := by
      have : 4 * T * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) hG0Impl.le
      nlinarith
    have a2 : N ^ 3 ≤ G := by
      have h1 : N ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ inlInr hN 3
      have h2 : (2 * T) ^ 3 = 8 * T ^ 3 := by ring
      linarith
    have a4Impl : (T ^ (a + 3)) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ ht0Impl.le hPowEqLeTrans_95 3
    have hPowEqLeTrans_13 : 8 ≤ G ^ 10 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ G) 10)
    have p1 : 0 ≤ 8 * (N * (G + 2)) := mul_nonneg (by norm_num) hS0
    have p2 : 0 ≤ N ^ 3 := pow_nonneg inlInr 3
    have p3Impl : 0 ≤ 8 * G ^ 2 * G := mul_nonneg (by positivity) hG0Impl.le
    have primrecGtPair : 0 ≤ 8 * G ^ 2 * G * G ^ 4 := mul_nonneg p3Impl (by positivity)
    calc 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) / ((T ^ (a + 3))⁻¹) ^ 3
        = 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) * (T ^ (a + 3)) ^ 3 := by
          rw [inv_pow, div_inv_eq_mul]
      _ ≤ 8 * G ^ 2 * G * G ^ 4 * G ^ 3 :=
          mul_le_mul (mul_le_mul (mul_le_mul a1 a2 p2 (by positivity)) r2 hD0 p3Impl) a4Impl
            (pow_nonneg ht0Impl.le 3) primrecGtPair
      _ = 8 * G ^ 10 := by ring
      _ ≤ G ^ 10 * G ^ 10 := mul_le_mul_of_nonneg_right hPowEqLeTrans_13 (by positivity)
      _ = G ^ 20 := by ring
  · have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos hT0Impl a)
    have h3 : 20 * N * (T ^ 3)⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ (pow_pos hT0Impl 3)]
      linarith
    rw [pow_add, mul_inv]
    calc 20 * N * ((T ^ a)⁻¹ * (T ^ 3)⁻¹) = (T ^ a)⁻¹ * (20 * N * (T ^ 3)⁻¹) := by ring
      _ ≤ (T ^ a)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = (T ^ a)⁻¹ / 2 := by ring

theorem logLePow_12 {T : ℝ} (a : ℕ) (hT : 100 ≤ T) :
    (T ^ a)⁻¹ / 2 + (T ^ (a + 3))⁻¹ + T * (3 * (T ^ (a + 2))⁻¹) ≤ (T ^ a)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hTne : T ≠ 0 := hT0Impl.ne'
  have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos hT0Impl a)
  have h3 : (T ^ (a + 3))⁻¹ = (T ^ a)⁻¹ * (T ^ 3)⁻¹ := by rw [pow_add, mul_inv]
  have h2 : T * (3 * (T ^ (a + 2))⁻¹) = 3 * (T ^ a)⁻¹ * T⁻¹ := by
    rw [pow_add, mul_inv, sq, mul_inv,
      show T * (3 * ((T ^ a)⁻¹ * (T⁻¹ * T⁻¹))) = 3 * (T ^ a)⁻¹ * T⁻¹ * (T * T⁻¹) by ring,
      mul_inv_cancel₀ hTne, mul_one]
  have i1Impl : T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ hT0Impl (by norm_num)]
    norm_num
    linarith
  have i3Impl : (T ^ 3)⁻¹ ≤ T⁻¹ := inv_anti₀ hT0Impl (le_self_pow₀ coefficientNormInProof (by norm_num))
  rw [h3, h2]
  nlinarith [mul_le_mul_of_nonneg_left i3Impl hs0.le, mul_le_mul_of_nonneg_left i1Impl hs0.le]

end ArtinLSeries.BoxTileEstimates.TsubTsubLeInrApplyTheory
