module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Real

namespace ZeroFreeHalfPlane.Field.HeLogSqrtTheory

set_option maxHeartbeats 800000 in
theorem mulBoundInProof_127 {T T' N β α κ n m F X D hMulBound_35 hIntegralBoundIdentity e' c : ℝ} (hT : 100 ≤ T) (hT' : T' = T ^ 20)
    (hN1 : T ^ 8 ≤ N) (hN2 : N ≤ 2 * T ^ 8) (hβ : T ^ 20 ≤ β) (heImpl : e' ≤ (T' ^ 2)⁻¹) (hn0Impl : 0 ≤ n)
    (hnm : n ≤ m) (hMulLeT : 24 * m ≤ T) (hκ : 0 ≤ κ) (hMulLeOne_3 : 16 * m * κ * T ≤ 1) (hF0 : 0 ≤ F) (hF : F ≤ 3 * (T ^ 3)⁻¹)
    (hClosedBallMembership : 0 ≤ X) (hX : X ≤ m * (2 * √T)) (hD0 : 0 ≤ D) (hD : D ≤ β * X)
    (hMulBound_44 : hMulBound_35 ≤ n * β / T' + 20 * e' * β) (hAddBound_32 : hIntegralBoundIdentity ≤ 2 * n * β / T' + 20 * n * e' * β)
    (hc0 : 0 ≤ c) (hc : c ≤ T ^ 2)
    (hmainImpl : N * (β * α - (β * (m * κ) + √T' * (hMulBound_35 + hIntegralBoundIdentity) + 2 * F * β * X)) ≤
      (√(N * T) + 10 * N * (T ^ 3)⁻¹) * D +
        10 ^ 6 * c * N ^ 2 * (T + 1) / (T ^ 3)⁻¹ * Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2)) :
    α ≤ 1 / (2 * T) := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have inlInr : 0 < N := lt_of_lt_of_le (by positivity) hN1
  have filterInProof_54 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hm0 : 0 ≤ m := le_trans hn0Impl hnm
  have hsTImpl : √T ≤ T / 10 := by
    have h10Impl : (10 : ℝ) ≤ √T := by
      rw [show (10 : ℝ) = √((10 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h := Real.mul_self_sqrt hT0Impl.le
    nlinarith
  have hsT' : √T' = T ^ 10 := by
    rw [hT', show T ^ 20 = (T ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsN : √(N * T) ≤ N * (T ^ 3)⁻¹ := by
    have hLe_56 : T ^ 7 ≤ N := le_trans (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) hN1
    have h1 : N * T ≤ (N * (T ^ 3)⁻¹) ^ 2 := by
      rw [show (N * (T ^ 3)⁻¹) ^ 2 = N ^ 2 / T ^ 6 by field_simp; try ring, le_div_iff₀ (by positivity)]
      calc N * T * T ^ 6 = N * T ^ 7 := by ring
        _ ≤ N * N := mul_le_mul_of_nonneg_left hLe_56 inlInr.le
        _ = N ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have eqnsInProof_3 : X ≤ T ^ 2 / 120 := by
    calc X ≤ m * (2 * √T) := hX
      _ ≤ m * (T / 5) := mul_le_mul_of_nonneg_left (by linarith) hm0
      _ ≤ (T / 24) * (T / 5) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 2 / 120 := by ring
  have hDb : D ≤ β * (T ^ 2 / 120) := le_trans hD (mul_le_mul_of_nonneg_left eqnsInProof_3 filterInProof_54.le)
  have hAD : (√(N * T) + 10 * N * (T ^ 3)⁻¹) * D ≤ (11 / 120) * N * (β / T) := by
    calc (√(N * T) + 10 * N * (T ^ 3)⁻¹) * D ≤ (11 * N * (T ^ 3)⁻¹) * (β * (T ^ 2 / 120)) :=
          mul_le_mul (by linarith) hDb hD0 (by positivity)
      _ = (11 / 120) * N * (β / T) := by field_simp; try ring
  have hPowEqBy_283 : 100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2 ≤ T ^ 17 := by
    have hT2Impl : (400 : ℝ) ≤ T ^ 2 := by nlinarith
    calc 100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2 = 100 * N * (T + 1) * T ^ 6 := by field_simp; try ring
      _ ≤ 100 * (2 * T ^ 8) * (2 * T) * T ^ 6 := by gcongr <;> linarith
      _ = 400 * T ^ 15 := by ring
      _ ≤ T ^ 2 * T ^ 15 := by gcongr
      _ = T ^ 17 := by ring
  have hLogBound_37 : Real.log T ≤ 2 * √T := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hT0Impl)
    rw [Real.log_sqrt hT0Impl.le] at h
    linarith
  have differentiableOnEqExp : Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2) ≤ (17 / 5) * T := by
    have hpos : 0 < 100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2 := by positivity
    calc Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2) ≤ Real.log (T ^ 17) := Real.log_le_log hpos hPowEqBy_283
      _ = 17 * Real.log T := by rw [Real.log_pow]; norm_num
      _ ≤ (17 / 5) * T := by linarith
  have hLogNonneg : 0 ≤ Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have h1 : ((T ^ 3)⁻¹) ^ 2 ≤ 1 := by
      apply pow_le_one₀ (by positivity)
      exact inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
    have hLogEqDivLeSelf : 1 ≤ N := le_trans (one_le_pow₀ coefficientNormInProof) hN1
    have h2 : (1 : ℝ) ≤ 100 * N * (T + 1) := by nlinarith
    linarith
  have hE : 10 ^ 6 * c * N ^ 2 * (T + 1) / (T ^ 3)⁻¹ * Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2) ≤
      (1 / 6) * N * (β / T) := by
    rw [show 10 ^ 6 * c * N ^ 2 * (T + 1) / (T ^ 3)⁻¹ = 10 ^ 6 * c * N ^ 2 * (T + 1) * T ^ 3 by field_simp]
    have hcoordEach_2 : (100000000 : ℝ) ≤ T ^ 4 := by
      calc (100000000 : ℝ) = 100 ^ 4 := by norm_num
        _ ≤ T ^ 4 := by gcongr
    have hβ' : 816 * 10 ^ 5 * T ^ 16 ≤ β := by
      calc 816 * 10 ^ 5 * T ^ 16 ≤ T ^ 4 * T ^ 16 := by gcongr; linarith
        _ = T ^ 20 := by ring
        _ ≤ β := hβ
    have hkeyImpl : (136 * 10 ^ 5) * T ^ 15 ≤ (1 / 6) * (β / T) := by
      rw [show (1 / 6) * (β / T) = β / (6 * T) by field_simp, le_div_iff₀ (by positivity)]
      calc (136 * 10 ^ 5) * T ^ 15 * (6 * T) = 816 * 10 ^ 5 * T ^ 16 := by ring
        _ ≤ β := hβ'
    have hP : 10 ^ 6 * c * N ^ 2 * (T + 1) * T ^ 3 ≤ 10 ^ 6 * T ^ 2 * N ^ 2 * (2 * T) * T ^ 3 := by
      gcongr; linarith
    calc 10 ^ 6 * c * N ^ 2 * (T + 1) * T ^ 3 * Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2)
        ≤ 10 ^ 6 * T ^ 2 * N ^ 2 * (2 * T) * T ^ 3 * ((17 / 5) * T) :=
          mul_le_mul hP differentiableOnEqExp hLogNonneg (by positivity)
      _ = (68 * 10 ^ 5) * N * (N * T ^ 7) := by ring
      _ ≤ (68 * 10 ^ 5) * N * (2 * T ^ 8 * T ^ 7) := by gcongr
      _ = N * ((136 * 10 ^ 5) * T ^ 15) := by ring
      _ ≤ N * ((1 / 6) * (β / T)) := mul_le_mul_of_nonneg_left hkeyImpl inlInr.le
      _ = (1 / 6) * N * (β / T) := by ring
  have hPrimrecSuccIdentity : β * (m * κ) ≤ (1 / 16) * (β / T) := by
    have h : m * κ ≤ 1 / (16 * T) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc β * (m * κ) ≤ β * (1 / (16 * T)) := mul_le_mul_of_nonneg_left h filterInProof_54.le
      _ = (1 / 16) * (β / T) := by field_simp
  have hPrimrecSuccIdentity_2 : √T' * (hMulBound_35 + hIntegralBoundIdentity) ≤ (1 / 16) * (β / T) := by
    have hPowEqLeTrans_4 : (20 : ℝ) ≤ T ^ 20 := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by norm_num))
    have h1 : 20 * e' ≤ 1 / T' := by
      rw [hT'] at heImpl ⊢
      rw [le_div_iff₀ (by positivity)]
      calc 20 * e' * T ^ 20 ≤ 20 * ((T ^ 20) ^ 2)⁻¹ * T ^ 20 := by gcongr
        _ = 20 * (T ^ 20)⁻¹ := by field_simp
        _ ≤ T ^ 20 * (T ^ 20)⁻¹ := by gcongr
        _ = 1 := by field_simp
    have he1 : 20 * e' * β ≤ β / T' := by
      calc 20 * e' * β = β * (20 * e') := by ring
        _ ≤ β * (1 / T') := mul_le_mul_of_nonneg_left h1 filterInProof_54.le
        _ = β / T' := by ring
    have he'' : 20 * n * e' * β ≤ n * β / T' := by
      calc 20 * n * e' * β = (n * β) * (20 * e') := by ring
        _ ≤ (n * β) * (1 / T') := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = n * β / T' := by ring
    have hsum : hMulBound_35 + hIntegralBoundIdentity ≤ (4 * n + 1) * β / T' := by
      have : (4 * n + 1) * β / T' = n * β / T' + β / T' + 2 * n * β / T' + n * β / T' := by ring
      linarith
    calc √T' * (hMulBound_35 + hIntegralBoundIdentity) ≤ T ^ 10 * ((4 * n + 1) * β / T') := by
          rw [hsT']; exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (4 * n + 1) * β / T ^ 10 := by rw [hT']; field_simp; try ring
      _ ≤ (T / 5) * β / T ^ 10 := by gcongr; linarith
      _ = (1 / 5) * (β / T) / T ^ 8 := by field_simp; try ring
      _ ≤ (1 / 5) * (β / T) / 100 := by
          gcongr
          calc (100 : ℝ) ≤ T := hT
            _ ≤ T ^ 8 := le_self_pow₀ coefficientNormInProof (by norm_num)
      _ ≤ (1 / 16) * (β / T) := by
          have : 0 < β / T := div_pos filterInProof_54 hT0Impl
          linarith
  have hPowIdentity_59 : 2 * F * β * X ≤ (1 / 20) * (β / T) := by
    calc 2 * F * β * X ≤ 2 * (3 * (T ^ 3)⁻¹) * β * (T ^ 2 / 120) := by gcongr
      _ = (1 / 20) * (β / T) := by field_simp; try ring
  have h1 : N * (β * α - (β * (m * κ) + √T' * (hMulBound_35 + hIntegralBoundIdentity) + 2 * F * β * X)) ≤
      N * ((31 / 120) * (β / T)) := by
    linarith
  have h2 := le_of_mul_le_mul_left h1 inlInr
  have h3 : β * α ≤ β * (13 / 30 / T) := by
    have : β * (13 / 30 / T) = (13 / 30) * (β / T) := by ring
    linarith
  have h4 := le_of_mul_le_mul_left h3 filterInProof_54
  calc α ≤ 13 / 30 / T := h4
    _ ≤ 1 / (2 * T) := by
        rw [div_le_div_iff₀ hT0Impl (by positivity)]
        nlinarith

end ZeroFreeHalfPlane.Field.HeLogSqrtTheory
