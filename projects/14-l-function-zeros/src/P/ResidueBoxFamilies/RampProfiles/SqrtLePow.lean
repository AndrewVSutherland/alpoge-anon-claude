module

public import Mathlib

@[expose] public section

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.RpowNonnegRpowMulTheory

theorem sqrtLePow_7 {T h Θ N z D ε δ o U : ℝ} {n M c : ℕ} (hc : 20000 ≤ c) (hT : (100 : ℝ) ^ c ≤ T)
    (hΘ : 100 ≤ Θ) (hPowBound_3 : Θ ^ c ≤ T) (hh : T ^ c ≤ h) (hN1 : 1 ≤ N) (cardInProof_125 : N ≤ T ^ (1 / 2000 : ℝ))
    (hM : (M : ℝ) ≤ Θ) (hLogBound_68 : Real.log T ≤ Θ) (hz : z ≤ Θ) (hn : (n : ℝ) ≤ 2 * T ^ (1 / (c : ℝ)))
    (hD : 0 ≤ D) (transcendentalZMod : N * D ≤ h * T / 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (ho : 0 ≤ o)
    (ho' : o ≤ T ^ (-(6 / 10 : ℝ))) (hδ : 0 ≤ δ) (hU : T ^ (1 / 1000 : ℝ) / 10 ≤ U) :
    (0 ≤ o + T ^ (-(19 / 20 : ℝ)) ∧ o + T ^ (-(19 / 20 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ 2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) ∧ 2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ 1 ∧
        0 ≤ 2 * δ + T ^ (-((1 / 3 : ℝ) ^ 5)) ∧ N * D ≤ h * T) ∧
      (1 ≤ Θ ^ 5 * Real.sqrt N ∧ Θ ^ 5 * Real.sqrt N ≤ T ∧ 0 ≤ N * D + h ∧ N * D + h ≤ h * T ∧
        0 ≤ Real.sqrt N * (o + T ^ (-(19 / 20 : ℝ))) + 1 / T ∧
        Real.sqrt N * (o + T ^ (-(19 / 20 : ℝ))) + 1 / T ≤ ((2 * Θ) ^ 10)⁻¹ ∧
        0 ≤ 2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) ∧
        2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ T ∧ 1 ≤ h * T ∧
      (Real.sqrt N * (o + T ^ (-(19 / 20 : ℝ))) + 1 / T) + 2 / T + 2 * (1 / T) ≤
        Real.sqrt N * o + T ^ (-(9 / 10 : ℝ)) ∧
      z + 2 * n * Real.log 2 ≤ U - 20 * Real.log T ∧ 0 ≤ Real.log T := by
  have coefficientNormInProof : 1 ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : 0 < T := lt_of_lt_of_le one_pos coefficientNormInProof
  obtain ⟨u, starProjectionInProof⟩ : ∃ u : ℝ, u = T ^ (1 / 20000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := starProjectionInProof ▸ Real.rpow_pos_of_pos hT0Impl _
  have hPowIdentity_300 : ∀ (k : ℕ) (r : ℝ), r = k / 20000 → T ^ r = u ^ k := by
    intro k r hr
    rw [show r = (1 / 20000 : ℝ) * (k : ℝ) by rw [hr]; ring, Real.rpow_mul hT0Impl.le, ← starProjectionInProof,
      Real.rpow_natCast]
  have hPowIdentity_639 : ∀ (k : ℕ) (r : ℝ), r = k / 20000 → T ^ (-r) = (u ^ k)⁻¹ := by
    intro k r hr
    rw [Real.rpow_neg hT0Impl.le, hPowIdentity_300 k r hr]
  have hTuImpl : T = u ^ 20000 := by
    have h := hPowIdentity_300 20000 1 (by norm_num)
    rwa [Real.rpow_one] at h
  have hOneDivIdentity_2 : 100 ≤ u := by
    have h1 : (100 : ℝ) ^ 20000 ≤ u ^ 20000 := by
      rw [← hTuImpl]
      exact le_trans (pow_le_pow_right₀ (by norm_num) hc) hT
    exact (pow_le_pow_iff_left₀ (by norm_num) hu0.le (by norm_num)).mp h1
  have hu1 : 1 ≤ u := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hMulLeU : Θ ≤ u := by
    have h1 : Θ ^ 20000 ≤ u ^ 20000 := by
      rw [← hTuImpl]
      exact le_trans (pow_le_pow_right₀ hOneStrictBound_2 hc) hPowBound_3
    exact (pow_le_pow_iff_left₀ (by linarith) hu0.le (by norm_num)).mp h1
  have hNu : N ≤ u ^ 10 := by
    rw [hPowIdentity_300 10 (1 / 2000) (by norm_num)] at cardInProof_125
    exact cardInProof_125
  have hUuImpl : u ^ 20 / 10 ≤ U := by
    rw [hPowIdentity_300 20 (1 / 1000) (by norm_num)] at hU
    exact hU
  have hcu : T ^ (1 / (c : ℝ)) ≤ u := by
    rw [starProjectionInProof]
    apply Real.rpow_le_rpow_of_exponent_le coefficientNormInProof
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc)
  have hn2 : (n : ℝ) ≤ 2 * u := le_trans hn (by linarith)
  have hSqrtEqSqrtLeSqrt_3 : Real.sqrt N ≤ u ^ 5 := by
    calc Real.sqrt N ≤ Real.sqrt ((u ^ 5) ^ 2) :=
          Real.sqrt_le_sqrt (le_trans hNu (le_of_eq (by ring)))
      _ = u ^ 5 := Real.sqrt_sq (pow_nonneg hu0.le 5)
  have hSqrtEqSqrtLeSqrt_5 : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
  have hLogBound_37 : 0 ≤ Real.log T := Real.log_nonneg coefficientNormInProof
  have hp : ∀ k : ℕ, 0 ≤ (u ^ k)⁻¹ := fun k => inv_nonneg.mpr (pow_nonneg hu0.le k)
  have hstepImpl : ∀ a b : ℕ, a < b → (u ^ b)⁻¹ * 100 ≤ (u ^ a)⁻¹ := by
    intro a b hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    have hd : 100 ≤ u ^ (d + 1) := le_trans hOneDivIdentity_2 (le_self_pow₀ hu1 (Nat.succ_ne_zero d))
    have hd0Impl : 0 < u ^ (d + 1) := pow_pos hu0 _
    rw [pow_add, mul_inv]
    have h1 : (u ^ (d + 1))⁻¹ * 100 ≤ 1 := by
      rw [inv_mul_le_iff₀ hd0Impl]
      linarith
    calc (u ^ a)⁻¹ * (u ^ (d + 1))⁻¹ * 100 = (u ^ a)⁻¹ * ((u ^ (d + 1))⁻¹ * 100) := by ring
      _ ≤ (u ^ a)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (hp a)
      _ = (u ^ a)⁻¹ := mul_one _
  have hPowIdentity_871 : ∀ a b k : ℕ, a + b = k → u ^ a * (u ^ k)⁻¹ = (u ^ b)⁻¹ := by
    intro a b k h
    subst h
    rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0.ne'), one_mul]
  have finsuppSingle_53 : ∀ r : ℝ, 1 / 20000 ≤ r → T ^ (-r) ≤ 1 / 100 := by
    intro r hr
    have h1 : 100 ≤ T ^ r :=
      le_trans hOneDivIdentity_2 (by rw [starProjectionInProof]; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hr)
    rw [Real.rpow_neg hT0Impl.le, one_div]
    exact inv_anti₀ (by norm_num) h1
  have hCompletionIdentityEqUnfold : ∀ r : ℝ, 0 ≤ T ^ r := fun r => Real.rpow_nonneg hT0Impl.le r
  have h0 : 0 ≤ h := le_trans (pow_nonneg hT0Impl.le c) hh
  have logNumberField_3 : u ≤ T := by
    rw [hTuImpl]
    exact le_self_pow₀ hu1 (by norm_num)
  have hBlockTriangularEqMatrix : 1 / T = (u ^ 20000)⁻¹ := by rw [hTuImpl, one_div]
  have hSqrtEqBy : Θ ^ 5 * Real.sqrt N ≤ u ^ 10 := by
    calc Θ ^ 5 * Real.sqrt N ≤ u ^ 5 * u ^ 5 :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hMulLeU 5) hSqrtEqSqrtLeSqrt_3 (Real.sqrt_nonneg _) (pow_nonneg hu0.le 5)
      _ = u ^ 10 := by ring
  have hPowEqPowOne : u ^ 10 ≤ T := by
    rw [hTuImpl]
    exact pow_le_pow_right₀ hu1 (by norm_num)
  have hu2 : 10000 ≤ u ^ 2 := by nlinarith
  rw [hPowIdentity_639 12000 (6 / 10) (by norm_num)] at ho'
  rw [hPowIdentity_639 19000 (19 / 20) (by norm_num), hPowIdentity_639 10000 (1 / 2) (by norm_num),
    hPowIdentity_639 18000 (9 / 10) (by norm_num)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, hLogBound_37⟩
  · exact add_nonneg ho (hp _)
  · have := hstepImpl 10000 12000 (by norm_num)
    have := hstepImpl 10000 19000 (by norm_num)
    linarith [hp 19000, hp 12000]
  · exact add_nonneg (by linarith) (hCompletionIdentityEqUnfold _)
  · have := finsuppSingle_53 ((1 / 3 : ℝ) ^ 5) (by norm_num)
    linarith
  · exact add_nonneg (by linarith) (hCompletionIdentityEqUnfold _)
  · nlinarith [mul_nonneg h0 hT0Impl.le]
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneStrictBound_2) hSqrtEqSqrtLeSqrt_5
  · linarith
  · exact add_nonneg (mul_nonneg (by linarith) hD) h0
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr (le_trans (by norm_num : (2 : ℝ) ≤ 100) (le_trans hOneDivIdentity_2 logNumberField_3)))]
  · exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg ho (hp _))) (by rw [hBlockTriangularEqMatrix]; exact hp _)
  · have hsum : o + (u ^ 19000)⁻¹ ≤ 2 * (u ^ 12000)⁻¹ := by
      have := hstepImpl 12000 19000 (by norm_num)
      linarith [hp 19000]
    have hs1 : Real.sqrt N * (o + (u ^ 19000)⁻¹) ≤ u ^ 5 * (2 * (u ^ 12000)⁻¹) :=
      mul_le_mul hSqrtEqSqrtLeSqrt_3 hsum (add_nonneg ho (hp _)) (pow_nonneg hu0.le 5)
    have e1 := hPowIdentity_871 5 11995 12000 (by norm_num)
    have hle : (2 * Θ) ^ 10 ≤ 1024 * u ^ 10 := by
      calc (2 * Θ) ^ 10 ≤ (2 * u) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
        _ = 1024 * u ^ 10 := by ring
    have hPowEqInvAnti : (1024 * u ^ 10)⁻¹ ≤ ((2 * Θ) ^ 10)⁻¹ := inv_anti₀ (pow_pos (by linarith) 10) hle
    have e2 : (1024 * u ^ 10)⁻¹ = 1024⁻¹ * (u ^ 10)⁻¹ := mul_inv _ _
    have s1 := hstepImpl 10 11994 (by norm_num)
    have s2 := hstepImpl 11994 11995 (by norm_num)
    have s3Impl := hstepImpl 10 19999 (by norm_num)
    have s4Impl := hstepImpl 19999 20000 (by norm_num)
    rw [hBlockTriangularEqMatrix]
    have e3Impl : u ^ 5 * (2 * (u ^ 12000)⁻¹) = 2 * (u ^ 5 * (u ^ 12000)⁻¹) := by ring
    linarith [hp 11995, hp 20000, hp 10]
  · exact add_nonneg (add_nonneg (by linarith) (hCompletionIdentityEqUnfold _)) (hCompletionIdentityEqUnfold _)
  · have := finsuppSingle_53 ((1 / 3 : ℝ) ^ 5) (by norm_num)
    have := finsuppSingle_53 ((1 / 3 : ℝ) ^ 6) (by norm_num)
    linarith
  · have hA : (2 * Θ) ^ 11 ≤ 2048 * u ^ 11 := by
      calc (2 * Θ) ^ 11 ≤ (2 * u) ^ 11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
        _ = 2048 * u ^ 11 := by ring
    have hM' : (M : ℝ) ≤ u := le_trans hM hMulLeU
    have hMN : (M : ℝ) * N ≤ (u ^ 6) ^ 2 := by
      calc (M : ℝ) * N ≤ u * u ^ 10 := mul_le_mul hM' hNu (by linarith) hu0.le
        _ = u ^ 11 := by ring
        _ ≤ u ^ 12 := pow_le_pow_right₀ hu1 (by norm_num)
        _ = (u ^ 6) ^ 2 := by ring
    have hB : Real.sqrt ((M : ℝ) * N) ≤ u ^ 6 := by
      calc Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt ((u ^ 6) ^ 2) := Real.sqrt_le_sqrt hMN
        _ = u ^ 6 := Real.sqrt_sq (pow_nonneg hu0.le 6)
    have hC : Real.log T ≤ u := le_trans hLogBound_68 hMulLeU
    have hMulEqGcdA : (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ 2048 * u ^ 11 * u ^ 6 * u :=
      mul_le_mul (mul_le_mul hA hB (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hu0.le 11)))
        hC hLogBound_37 (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu0.le 11)) (pow_nonneg hu0.le 6))
    have hAddIdentity_74 : 2048 * u ^ 11 * u ^ 6 * u = 2048 * u ^ 18 := by ring
    have hPowEqPowLePowRight_176 : u ^ 10 ≤ u ^ 18 := pow_le_pow_right₀ hu1 (by norm_num)
    have hPowEqBy_617 : 10000 * u ^ 18 ≤ u ^ 20 := by
      calc 10000 * u ^ 18 ≤ u ^ 2 * u ^ 18 := mul_le_mul_of_nonneg_right hu2 (pow_nonneg hu0.le _)
        _ = u ^ 20 := by ring
    have hPowEqBy_753 : u ^ 20 ≤ T := by
      rw [hTuImpl]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    linarith [pow_nonneg hu0.le 18]
  · exact one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ coefficientNormInProof) hh) coefficientNormInProof
  · have hSumMemSupport : Real.sqrt N * (u ^ 19000)⁻¹ ≤ u ^ 5 * (u ^ 19000)⁻¹ :=
      mul_le_mul_of_nonneg_right hSqrtEqSqrtLeSqrt_3 (hp _)
    have e1 := hPowIdentity_871 5 18995 19000 (by norm_num)
    have s1 := hstepImpl 18000 18995 (by norm_num)
    have s2 := hstepImpl 18000 20000 (by norm_num)
    have hPowEqLeTrans_3 : 2 / T = 2 * (u ^ 20000)⁻¹ := by rw [hTuImpl]; ring
    have ex : Real.sqrt N * (o + (u ^ 19000)⁻¹) = Real.sqrt N * o + Real.sqrt N * (u ^ 19000)⁻¹ := by ring
    rw [hBlockTriangularEqMatrix, hPowEqLeTrans_3, ex]
    linarith [hp 18995, hp 20000]
  · have hln2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hLogEqLogNonneg_94 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hnl : (n : ℝ) * Real.log 2 ≤ 2 * u * 1 := mul_le_mul hn2 hln2 hLogEqLogNonneg_94 (by linarith)
    have hPowEqBy_653 : 250 ≤ u ^ 19 := by
      have : u ^ 2 ≤ u ^ 19 := pow_le_pow_right₀ hu1 (by norm_num)
      linarith
    have hLeAddSelfIdentity : 250 * u ≤ u ^ 20 := by
      calc 250 * u ≤ u ^ 19 * u := mul_le_mul_of_nonneg_right hPowEqBy_653 hu0.le
        _ = u ^ 20 := by ring
    have hC : Real.log T ≤ u := le_trans hLogBound_68 hMulLeU
    linarith

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.RpowNonnegRpowMulTheory
