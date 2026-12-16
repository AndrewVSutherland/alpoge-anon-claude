module

public import P.BoxTileEstimates.ModulusFrames.Frame

@[expose] public section

noncomputable section

namespace ArtinLSeries.SqrtFrameTheory.OneLeMulOfOneLeOfOneLeSqrtTheory.HeightLogHeightCondition_4

set_option maxHeartbeats 800000 in
theorem exceptionalLeErr {C T S M β n z t L D W ε evalTaylor_4 evalTaylor_3 o R Rx : ℝ} (hC : 0 < C) (hCS : C ≤ S) (hz : 10 ^ 6 ≤ z)
    (hCoeffMemS : z ≤ S) (hST : S ^ 40 ≤ T) (hPowBound_72 : T ^ 4 ≤ β) (hM1 : 1 ≤ M) (hn1 : 1 ≤ n) (hnz : n ≤ z)
    (ht0Impl : 0 ≤ t) (ht : t ≤ 2 * n * β) (hL0Impl : 0 ≤ L) (hL : L ≤ 2 * z) (hW : 0 ≤ W) (hε0 : 0 ≤ ε) (hSubMemPow : ε ≤ 1)
    (hONonneg_2 : 0 ≤ o) (ho : o ≤ (S ^ 10)⁻¹)
    (hSqrtBound_5 : evalTaylor_4 ≤ 100 * M / Real.sqrt T + ε * Real.sqrt M * Real.sqrt (3 * z * M))
    (hValueNonneg_58 : 0 ≤ evalTaylor_3) (hSqrtBound_2 : evalTaylor_3 ≤ Real.sqrt (M * (z + 1)) + ε * Real.sqrt M)
    (hR1 : 1 ≤ R) (castAddInProof_7 : 0 ≤ Rx) (sqrtInProof_24 : 2 * (R + Rx + 4) ≤ 4 * T ^ 2) :
    D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
        t * L * (evalTaylor_4 + evalTaylor_3 ^ 2 / (2 * S ^ 10)) + C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
        S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) +
        2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤
      D - W + M * β * (20 * ε * n * z ^ 2 + 9 / z) := by
  have hz0Impl : 0 < z := by linarith
  have hz' : z ≠ 0 := hz0Impl.ne'
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hS' : S ≠ 0 := hS0.ne'
  have hPowEqLeTrans_10 : 0 < S ^ 10 := pow_pos hS0 10
  have hLamEqPowLePowRight : 1 ≤ S ^ 40 := one_le_pow₀ hS1
  have coefficientNormInProof : 1 ≤ T := le_trans hLamEqPowLePowRight hST
  have hT0Impl : 0 < T := by linarith
  have hcoordEach_2 : 1 ≤ T ^ 4 := one_le_pow₀ coefficientNormInProof
  have filterInProof_54 : 0 < β := by linarith
  have hM0Impl : 0 < M := by linarith
  have hn0Impl : 0 < n := by linarith
  have hB0 : 0 < M * β := mul_pos hM0Impl filterInProof_54
  have hu0 : 0 ≤ M * β / z := div_nonneg hB0.le hz0Impl.le
  have isNilpotentInProof_21 : 0 ≤ ε * n * z ^ 2 * (M * β) := by
    have := mul_nonneg (mul_nonneg hε0 hn0Impl.le) (sq_nonneg z)
    exact mul_nonneg this hB0.le
  have hMulEqMulNonneg_85 : 0 ≤ t * L := mul_nonneg ht0Impl hL0Impl
  have h4 : 0 ≤ 4 * n * β * z := by
    have := mul_nonneg (mul_nonneg hn0Impl.le filterInProof_54.le) hz0Impl.le
    linarith
  have eNNRealOfReal_9 : t * L ≤ 4 * n * β * z := by
    have := mul_le_mul ht hL hL0Impl (by linarith)
    linarith
  have hPowEqPowLePowLeft_36 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hz0Impl.le hCoeffMemS 2
  have hSqrtEqBy_30 : Real.sqrt (3 * z) ≤ z := by
    calc Real.sqrt (3 * z) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq hz0Impl.le
  have hSqrtEqSqrtNonneg_10 : 0 ≤ Real.sqrt (3 * z) := Real.sqrt_nonneg _
  have hOneLeSM : Real.sqrt M ≤ M := by
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq hM0Impl.le
  have hsplit : Real.sqrt (3 * z * M) = Real.sqrt (3 * z) * Real.sqrt M := by
    rw [Real.sqrt_mul (by linarith)]
  have hQ : Real.sqrt M * Real.sqrt (3 * z * M) = M * Real.sqrt (3 * z) := by
    rw [hsplit, mul_comm (Real.sqrt (3 * z)), ← mul_assoc, Real.mul_self_sqrt hM0Impl.le]
  have hAevalGtElim : 0 ≤ Real.sqrt (3 * z * M) := Real.sqrt_nonneg _
  have hSqrtEqBy_31 : Real.sqrt (3 * z * M) ≤ z * M := by
    rw [hsplit]
    exact mul_le_mul hSqrtEqBy_30 hOneLeSM (Real.sqrt_nonneg _) hz0Impl.le
  have H1 : L * (2 * M * β / z ^ 2) ≤ 4 * (M * β / z) := by
    calc L * (2 * M * β / z ^ 2) ≤ 2 * z * (2 * M * β / z ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg (by linarith) (sq_nonneg z))
      _ = 4 * (M * β / z) := by field_simp <;> ring
  have H2 : L * (M * β / S ^ 2) ≤ 2 * (M * β / z) := by
    calc L * (M * β / S ^ 2) ≤ 2 * z * (M * β / S ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg hB0.le (sq_nonneg S))
      _ = 2 * (M * β / z) * (z ^ 2 / S ^ 2) := by field_simp <;> ring
      _ ≤ 2 * (M * β / z) * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hPowEqPowLePowLeft_36 (sq_nonneg S)) (by linarith)
      _ = 2 * (M * β / z) := mul_one _
  have H3Impl : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) ≤ 4 * ε * n * z ^ 2 * (M * β) := by
    have k1Impl : ε * (M * Real.sqrt (3 * z)) ≤ ε * (M * z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSqrtEqBy_30 hM0Impl.le) hε0
    have k2Impl := mul_le_mul eNNRealOfReal_9 k1Impl (mul_nonneg hε0 (mul_nonneg hM0Impl.le hSqrtEqSqrtNonneg_10)) h4
    have e : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) = t * L * (ε * (Real.sqrt M * Real.sqrt (3 * z * M))) := by ring
    rw [e, hQ]
    linarith
  have CharZeroIsAlgClosedCondition_2 : t * L * evalTaylor_4 ≤ t * L * (100 * M / Real.sqrt T) + t * L * (ε * Real.sqrt M * Real.sqrt (3 * z * M)) := by
    have := mul_le_mul_of_nonneg_left hSqrtBound_5 hMulEqMulNonneg_85
    linarith
  have hsTImpl : S ^ 20 ≤ Real.sqrt T := by
    calc S ^ 20 = Real.sqrt ((S ^ 20) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt (by
          calc (S ^ 20) ^ 2 = S ^ 40 := by ring
            _ ≤ T := hST)
  have hz4Impl : z ^ 4 ≤ S ^ 20 := by
    have h1 : z ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ hz0Impl.le hCoeffMemS 4
    have h2 : S ^ 4 ≤ S ^ 20 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hPowEqBy_687 : n * z ^ 2 ≤ z ^ 3 := by
    have := mul_le_mul_of_nonneg_right hnz (sq_nonneg z)
    linarith
  have hPowEqBy_560 : 800 * z ^ 3 ≤ z ^ 4 := by
    have := mul_le_mul_of_nonneg_right (show (800 : ℝ) ≤ z by linarith) (pow_nonneg hz0Impl.le 3)
    linarith
  have hSqrtEqSqrtPos : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0Impl
  have hSqrtEqBy_39 : t * L * (100 * M / Real.sqrt T) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (100 * M / Real.sqrt T) ≤ 4 * n * β * z * (100 * M / Real.sqrt T) :=
          mul_le_mul_of_nonneg_right eNNRealOfReal_9 (div_nonneg (by linarith) hSqrtEqSqrtPos.le)
      _ = M * β / z * (400 * n * z ^ 2 / Real.sqrt T) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ hSqrtEqSqrtPos]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have hw : Real.sqrt (z + 1) ≤ z := by
    calc Real.sqrt (z + 1) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq hz0Impl.le
  have hw0 : 0 ≤ Real.sqrt (z + 1) := Real.sqrt_nonneg _
  have hw2Impl : Real.sqrt (z + 1) ^ 2 = z + 1 := Real.sq_sqrt (by linarith)
  have hHahnSeriesIdentity : evalTaylor_3 ≤ Real.sqrt M * (Real.sqrt (z + 1) + 1) := by
    rw [Real.sqrt_mul hM0Impl.le] at hSqrtBound_2
    have := mul_le_of_le_one_left (Real.sqrt_nonneg M) hSubMemPow
    linarith
  have hOneIdentity_12 : evalTaylor_3 ^ 2 ≤ 4 * z * M := by
    have h1 := pow_le_pow_left₀ hValueNonneg_58 hHahnSeriesIdentity 2
    rw [mul_pow, Real.sq_sqrt hM0Impl.le] at h1
    have h2 : (Real.sqrt (z + 1) + 1) ^ 2 ≤ 4 * z := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hM0Impl.le
    linarith
  have hPowEqBy_530 : 16 * n * z ^ 3 ≤ S ^ 9 := by
    have h1 := mul_le_mul_of_nonneg_right hnz (pow_nonneg hz0Impl.le 3)
    have h2 := mul_le_mul_of_nonneg_right (show (16 : ℝ) ≤ z by linarith) (pow_nonneg hz0Impl.le 4)
    have h3 : z ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ hz0Impl.le hCoeffMemS 5
    have h4 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hPowEqPowLePowRight_154 : S ^ 9 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have PolynomialIsAlgebraicCondition : t * L * (evalTaylor_3 ^ 2 / (2 * S ^ 10)) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (evalTaylor_3 ^ 2 / (2 * S ^ 10)) ≤ 4 * n * β * z * (4 * z * M / (2 * S ^ 10)) :=
          mul_le_mul eNNRealOfReal_9 (div_le_div_of_nonneg_right hOneIdentity_12 (by positivity))
            (div_nonneg (sq_nonneg evalTaylor_3) (by positivity)) h4
      _ = M * β / z * (8 * n * z ^ 3 / S ^ 10) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ hPowEqLeTrans_10]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have hOLePow : o + 1 / T ≤ 2 / S ^ 10 := by
    have h1 : S ^ 10 ≤ T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
    have h2 : 1 / T ≤ 1 / S ^ 10 := one_div_le_one_div_of_le hPowEqLeTrans_10 h1
    rw [inv_eq_one_div] at ho
    calc o + 1 / T ≤ 1 / S ^ 10 + 1 / S ^ 10 := add_le_add ho h2
      _ = 2 / S ^ 10 := by ring
  have hAddIdentity_297 : 0 ≤ o + 1 / T := by positivity
  have CharZeroIsAlgClosedCondition_6 : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) ≤ 1 / 2 * (M * β / z) := by
    have a1 : C * (t * L) ≤ S * (4 * n * β * z) := mul_le_mul hCS eNNRealOfReal_9 hMulEqMulNonneg_85 hS0.le
    have a2 := mul_le_mul a1 hOLePow hAddIdentity_297 (mul_nonneg hS0.le h4)
    have a3 := mul_le_mul a2 hSqrtEqBy_31 hAevalGtElim (mul_nonneg (mul_nonneg hS0.le h4) (by positivity))
    have e : S * (4 * n * β * z) * (2 / S ^ 10) * (z * M) = M * β / z * (8 * n * z ^ 3 / S ^ 9) := by
      field_simp <;> ring
    have a4Impl : M * β / z * (8 * n * z ^ 3 / S ^ 9) ≤ M * β / z * (1 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0
      rw [div_le_iff₀ (pow_pos hS0 9)]
      linarith
    have e2 : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) = C * (t * L) * (o + 1 / T) * Real.sqrt (3 * z * M) := by ring
    rw [e2]
    linarith
  have hWittVectorIdentity : 8000 * z ^ 2 * S ^ 10 ≤ β := by
    have h1 := mul_le_mul_of_nonneg_right (show (8000 : ℝ) ≤ z by linarith) (sq_nonneg z)
    have h2 : z ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ hz0Impl.le hCoeffMemS 3
    have h3 : S ^ 13 ≤ S ^ 160 := pow_le_pow_right₀ hS1 (by norm_num)
    have h4 : S ^ 160 ≤ T ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hST 4
      calc S ^ 160 = (S ^ 40) ^ 4 := by ring
        _ ≤ T ^ 4 := this
    have h5 := mul_le_mul_of_nonneg_right (show 8000 * z ^ 2 ≤ S ^ 3 by linarith) (pow_nonneg hS0.le 10)
    have e : S ^ 3 * S ^ 10 = S ^ 13 := by ring
    linarith
  have hSqrtEqBy_5 : S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) ≤ 1 / 2 * (M * β / z) := by
    have h1 : Real.sqrt (3 * z * M) + 1 ≤ 2 * z * M := by
      have : 1 ≤ z * M := one_le_mul_of_one_le_of_one_le (by linarith) hM1
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2000 * S ^ 10 by positivity)
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_left hWittVectorIdentity hM0Impl.le
    have h5 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * z by linarith)
    linarith
  have hClosedBallMembership : 0 < R + Rx + 4 := by linarith
  have hNormLeT : R + Rx + 4 ≤ 2 * T ^ 2 := by linarith
  have hByIdentity_636 : 64 ≤ T := by
    have h1 : z ^ 2 ≤ S ^ 40 := le_trans hPowEqPowLePowLeft_36 (pow_le_pow_right₀ hS1 (by norm_num))
    have := mul_le_mul hz hz (by norm_num) hz0Impl.le
    linarith
  have differentiableOnEqExp : Real.log (32 * (R + Rx + 4) * T) ≤ 4 * T := by
    have h1 : 32 * (R + Rx + 4) * T ≤ T ^ 4 := by
      have := mul_le_mul_of_nonneg_right hNormLeT hT0Impl.le
      have h2 := mul_le_mul_of_nonneg_right hByIdentity_636 (pow_nonneg hT0Impl.le 3)
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos hT0Impl
    push_cast at h2
    linarith
  have hLogNonneg : 0 ≤ Real.log (32 * (R + Rx + 4) * T) :=
    Real.log_nonneg (by
      have := mul_le_mul (show (1 : ℝ) ≤ 32 * (R + Rx + 4) by linarith) coefficientNormInProof zero_le_one (by linarith)
      linarith)
  have IndepMatrixCondition : 2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤ 1 / 2 * (M * β / z) := by
    have h1 := mul_le_mul hNormLeT differentiableOnEqExp hLogNonneg (by positivity)
    have hzT : 32000 * z ≤ T := by
      have h2 : z ^ 2 ≤ S ^ 40 := le_trans hPowEqPowLePowLeft_36 (pow_le_pow_right₀ hS1 (by norm_num))
      have := mul_le_mul_of_nonneg_right (show (32000 : ℝ) ≤ z by linarith) hz0Impl.le
      linarith
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_right hzT (pow_nonneg hT0Impl.le 3)
    have h5 := le_mul_of_one_le_left filterInProof_54.le hM1
    have h6Impl := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ z by linarith)
    linarith
  have intermediateFieldIndepConditionMap : M * β * (20 * ε * n * z ^ 2 + 9 / z) = 20 * (ε * n * z ^ 2 * (M * β)) + 9 * (M * β / z) := by
    field_simp
  linarith

end ArtinLSeries.SqrtFrameTheory.OneLeMulOfOneLeOfOneLeSqrtTheory.HeightLogHeightCondition_4

end
