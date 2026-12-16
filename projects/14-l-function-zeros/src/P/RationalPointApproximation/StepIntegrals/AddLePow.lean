module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.PowRpowInvNatCastPowLeOfLeOneTheory

theorem addLePow_67 {N r r' H ε e κ : ℝ} {K : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (hH : 0 ≤ H) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (he : 0 < e) (hELeMul : e ≤ (ε / (40 * N * r * r')) ^ 4)
    (hκ : 0 ≤ κ)
    (hK1 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    e + 2 * κ ≤ 1 ∧
    2 * N * r * r' + ε / 2 + 2 * κ * N * (8 * N * r * r' / e) ≤ 8 * N * r * r' / e * e ∧
    2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * (8 * N * r * r' / e) ≤
      ε / 2 ∧
    8 * N * r * r' / e * (N * H) + N * (H + r * r) + N * (r * r) < K * (ε / 2) := by
  have inlInr : 0 ≤ N := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hValueNonneg_55 : 0 ≤ r' := by linarith
  have hLogBound : N ≤ N * r := le_mul_of_one_le_right inlInr hr
  have hMulEqLeMulOfOneLeRight_10 : N * r ≤ N * r * r' := le_mul_of_one_le_right (by linarith) hr'
  have hMulEqLeMulOfOneLeLeft_21 : r ≤ N * r := le_mul_of_one_le_left hr0 hN
  have hM1 : 1 ≤ N * r * r' := by linarith
  have hG : N * r * r' ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * r * r' * (H + 1) by ring]
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hNsubH : N * (H + 1) ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * (H + 1) * (r * r') by ring]
    exact le_mul_of_one_le_right (mul_nonneg inlInr (by linarith)) (one_le_mul_of_one_le_of_one_le hr hr')
  have hden : (0 : ℝ) < 40 * N * r * r' := by linarith
  have ht0Impl : 0 < ε / (40 * N * r * r') := div_pos hε hden
  have hLtOfLeOfLtIdentity : ε / (40 * N * r * r') ≤ ε / 40 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have ht1Impl : ε / (40 * N * r * r') ≤ 1 := by linarith
  have idealMembershipAddBound : (ε / (40 * N * r * r')) ^ 4 ≤ ε / (40 * N * r * r') :=
    pow_le_of_le_one ht0Impl.le ht1Impl (by norm_num)
  have hUnfoldIdentity_12 : 40 * e ≤ ε := by linarith
  have he1 : e ≤ 1 / 40 := by linarith
  obtain ⟨X, hAlgebraMapEqEval⟩ : ∃ X, X = N * (H + 1) * r * r' / e := ⟨_, rfl⟩
  rw [← hAlgebraMapEqEval] at hK1 hK2
  have hXe : X * e = N * (H + 1) * r * r' := by
    rw [hAlgebraMapEqEval]
    exact div_mul_cancel₀ _ he.ne'
  have hGX : N * (H + 1) * r * r' ≤ X := by
    rw [hAlgebraMapEqEval, le_div_iff₀ he]
    nlinarith
  have hX1 : 1 ≤ X := by linarith
  have hClosedBallMembership : 0 < X := by linarith
  have hX2 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have varsX : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have hPowEqPowLePowRight_67 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have hPowEqPowLePowRight_51 : X ^ 1 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have hValuationIdentity_27 : X ^ 1 ≤ X ^ 2 := pow_le_pow_right₀ hX1 (by norm_num)
  have hMulLeMulLeftIdentity : 1 ≤ X ^ 4 := one_le_pow₀ hX1
  have hPowEqOneLePow_88 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hXC : X ^ 4 ≤ X ^ (152 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1 (show (4 : ℝ) ≤ 152 by norm_num)
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  obtain ⟨q, rangePolynomial_2⟩ : ∃ q, q = κ ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← rangePolynomial_2] at hK1
  have hq0Impl : 0 ≤ q := rangePolynomial_2 ▸ Real.rpow_nonneg hκ _
  have hPowIdentity_497 : κ = q ^ 4 := by
    rw [rangePolynomial_2, ← Real.rpow_natCast, ← Real.rpow_mul hκ]
    norm_num
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hIrreducibleIdentity : 152 * X ^ 4 * q ≤ 1 := by
    have h1 : q ≤ (K + 1) * q := le_mul_of_one_le_left hq0Impl (by linarith)
    have h2 : 152 * X ^ 4 ≤ 152 * X ^ (152 : ℝ) := by linarith
    calc 152 * X ^ 4 * q ≤ 152 * X ^ (152 : ℝ) * ((K + 1) * q) :=
          mul_le_mul h2 h1 hq0Impl (by linarith)
      _ ≤ 1 := hK1
  have hq1Impl : q ≤ 1 / 152 := by nlinarith [mul_le_mul_of_nonneg_right hMulLeMulLeftIdentity hq0Impl]
  have flatVleft_3 : κ ≤ q := by
    rw [hPowIdentity_497]
    exact pow_le_of_le_one hq0Impl (by linarith) (by norm_num)
  have hKX : 152 * X ^ 4 ≤ K := by linarith
  have ha0 : 0 ≤ 8 * N * r * r' / e := div_nonneg (by linarith) he.le
  have hae : 8 * N * r * r' / e * e = 8 * N * r * r' := div_mul_cancel₀ _ he.ne'
  have hAStrictBound_2 : 8 * N * r * r' / e ≤ 8 * X := by
    rw [hAlgebraMapEqEval, div_le_iff₀ he,
      show 8 * (N * (H + 1) * r * r' / e) * e = 8 * (N * (H + 1) * r * r') by
        rw [mul_assoc, div_mul_cancel₀ _ he.ne']]
    linarith
  have hNX : N ≤ X := by linarith
  have hMulIdentity_436 : N * H ≤ X := by linarith
  have extInProof_17 : N * r * r' ≤ X := by linarith
  have hrX : r ≤ X := by linarith
  have hMulIdentity_252 : N * r ≤ X := by linarith
  have hMvPolynomialEqBy_3 : 40 ≤ ε * X := by
    have h := mul_le_mul_of_nonneg_right hUnfoldIdentity_12 hClosedBallMembership.le
    linarith
  have hMulEqMulNonneg_50 : κ * N * (8 * N * r * r' / e) ≤ q * X * (8 * X) :=
    mul_le_mul (mul_le_mul flatVleft_3 hNX inlInr hq0Impl) hAStrictBound_2 ha0 (mul_nonneg hq0Impl hClosedBallMembership.le)
  have hMulLeMulOfNonnegRightIdentity_49 := mul_le_mul_of_nonneg_right hX2 hq0Impl
  have hMulLeMulOfNonnegRightIdentity_56 := mul_le_mul_of_nonneg_right varsX hq0Impl
  have hsq : √r' ≤ r' := by
    have h := Real.sqrt_le_sqrt (show r' ≤ r' ^ 2 by nlinarith)
    rwa [Real.sqrt_sq hValueNonneg_55] at h
  have hSqrtEqMulNonneg : 0 ≤ √r' := Real.sqrt_nonneg _
  obtain ⟨t, htdef⟩ : ∃ t, t = ε / (40 * N * r * r') := ⟨_, rfl⟩
  rw [← htdef] at ht0Impl idealMembershipAddBound hELeMul
  have htMImpl : N * r * r' * t * 40 = ε := by
    rw [htdef, show N * r * r' * (ε / (40 * N * r * r')) * 40 =
      ε / (40 * N * r * r') * (40 * N * r * r') by ring]
    exact div_mul_cancel₀ ε hden.ne'
  have h4 : e + 2 * κ ≤ (t + 2 * q) ^ 4 := by
    have hexpImpl : (t + 2 * q) ^ 4 =
        t ^ 4 + 16 * q ^ 4 + (8 * (t ^ 3 * q) + 24 * (t ^ 2 * q ^ 2) + 32 * (t * q ^ 3)) := by ring
    have h3 := mul_nonneg (pow_nonneg ht0Impl.le 3) hq0Impl
    have h2 := mul_nonneg (pow_nonneg ht0Impl.le 2) (pow_nonneg hq0Impl 2)
    have h1 := mul_nonneg ht0Impl.le (pow_nonneg hq0Impl 3)
    have h0 := pow_nonneg hq0Impl 4
    rw [hexpImpl, hPowIdentity_497]
    linarith
  have hw : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ t + 2 * q := by
    have depCondition_6 : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ ((t + 2 * q) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) h4 (by norm_num)
      _ = t + 2 * q := by
          rw [depCondition_6]
          exact Real.pow_rpow_inv_natCast (by linarith) (by norm_num)
  have hA1 : N * r * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ N * r * √r' * (t + 2 * q) :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg inlInr hr0) hSqrtEqMulNonneg)
  have hA2 : N * r * √r' ≤ N * r * r' := mul_le_mul_of_nonneg_left hsq (mul_nonneg inlInr hr0)
  have hA3 : N * r * √r' * t ≤ N * r * r' * t := mul_le_mul_of_nonneg_right hA2 ht0Impl.le
  have frameInProof_4 : N * r * √r' * q ≤ X * q := mul_le_mul_of_nonneg_right (hA2.trans extInProof_17) hq0Impl
  have hMap_10 : N * κ ≤ X * q := mul_le_mul hNX flatVleft_3 hκ hClosedBallMembership.le
  have hPowLeA_2 : (22 * X * q + 16 * X ^ 2 * q) * X ≤ 38 * (X ^ 4 * q) := by linarith
  have tailInProof_6 : 22 * X * q + 16 * X ^ 2 * q ≤ ε / 4 := by
    have h : (22 * X * q + 16 * X ^ 2 * q) * X ≤ ε / 4 * X := by linarith
    exact le_of_mul_le_mul_right h hClosedBallMembership
  have hB1 : 8 * N * r * r' / e * (N * H) ≤ 8 * X * X :=
    mul_le_mul hAStrictBound_2 hMulIdentity_436 (mul_nonneg inlInr hH) (by linarith)
  have hB2 : N * (r * r) ≤ X * X := by
    rw [show N * (r * r) = N * r * r by ring]
    exact mul_le_mul hMulIdentity_252 hrX hr0 hClosedBallMembership.le
  have frameInProof_3 := mul_le_mul_of_nonneg_left hMvPolynomialEqBy_3 (pow_nonneg hClosedBallMembership.le 3)
  have frameInProof_8 := mul_le_mul_of_nonneg_right hKX hε.le
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  rw [hae]
  linarith

end ArtinLSeries.PlaceApproximation.PowRpowInvNatCastPowLeOfLeOneTheory

