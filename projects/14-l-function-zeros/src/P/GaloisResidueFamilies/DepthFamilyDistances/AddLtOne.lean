module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.HcsSetIntegralNonnegTheory

theorem addLtOne {T G e Λ R' N S K d c : ℝ} (hT : 100 ≤ T) (hIndepGt : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hR' : 0 ≤ R') (hPowBound_92 : R' ≤ 10 * T ^ 2 / e) (inlInr : 0 ≤ N) (hN : N ≤ T)
    (hc0 : 0 ≤ c) (hc : c ≤ T) (hd0Impl : 0 ≤ d) (hd : d ≤ T) (hS : S = G + R' + 2) (hK : K = e ^ 2 / (8 * S)) :
    1 / 10 + d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) < 1 := by
  have hT0Impl : 0 < T := by linarith
  have hG0Impl : 0 < G := by linarith
  have hEBound : e * T ≤ 1 := by rwa [le_div_iff₀ hT0Impl] at he1
  set Q := G / e with hQEqAdd
  have hGLeLam : G ≤ Q := by rw [hQEqAdd, le_div_iff₀ he]; nlinarith
  have hLogLePow_16 : T * T ≤ Q := by
    rw [hQEqAdd, le_div_iff₀ he]; nlinarith
  have hMapSubLeIdentity : 10 ^ 4 ≤ Q := by nlinarith
  have hQ1Impl : 1 ≤ Q := by linarith
  have hAevalGtElim : 0 < Q := by linarith
  have hDualNumberIdentity_2 : T ≤ Q := by nlinarith
  have hAddEquivIdentity : 1 ≤ e * Q := by rw [hQEqAdd, mul_div_cancel₀ _ he.ne']; linarith
  have hPowEqBy_250 : R' ≤ 10 * Q ^ 2 := by
    have h1 : 10 * T ^ 2 / e ≤ 10 * Q ^ 2 := by
      rw [div_le_iff₀ he]
      have : T ^ 2 ≤ Q * G := by nlinarith
      nlinarith
    linarith
  have hS0 : 0 < S := by rw [hS]; linarith
  have extInProof_25 : S ≤ 13 * Q ^ 2 := by rw [hS]; nlinarith
  have h3 : 1 / e ≤ Q := by rw [div_le_iff₀ he]; linarith
  have hS2 : S ^ 2 ≤ 169 * Q ^ 4 := by nlinarith
  have extInProof_4 : S * (2 * S / e) ≤ 338 * Q ^ 5 := by
    have h2 : S * (2 * S / e) = 2 * S ^ 2 * (1 / e) := by field_simp
    rw [h2]
    have : 0 ≤ 1 / e := by positivity
    have h4 : 2 * S ^ 2 * (1 / e) ≤ 2 * (169 * Q ^ 4) * Q := by gcongr
    nlinarith
  have hMulIdentity_459 : 0 ≤ S * (2 * S / e) := by positivity
  have hPowEqOneLePow_5 : Q ≤ Q ^ 5 := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ 5 := pow_le_pow_right₀ hQ1Impl (by norm_num)
  have hPowEqPowLePowRight_221 : Q ^ 2 ≤ Q ^ 5 := pow_le_pow_right₀ hQ1Impl (by norm_num)
  have hinner : G + c * (N + 1) + c * S * (2 * S / e) ≤ 400 * Q ^ 6 := by
    have cardInProof_126 : c * (N + 1) ≤ Q * (Q + 1) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hcSImpl : c * S * (2 * S / e) ≤ Q * (338 * Q ^ 5) := by
      rw [mul_assoc]; exact mul_le_mul (by linarith) extInProof_4 hMulIdentity_459 (by linarith)
    have h6Impl : Q * (338 * Q ^ 5) = 338 * Q ^ 6 := by ring
    have hMulLeOne_2 : Q * (Q + 1) = Q ^ 2 + Q := by ring
    have hPowEqPowLePowRight_224 : Q ^ 2 ≤ Q ^ 6 := pow_le_pow_right₀ hQ1Impl (by norm_num)
    have hPowIdentity_130 : Q ≤ Q ^ 6 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 6 := pow_le_pow_right₀ hQ1Impl (by norm_num)
    linarith
  have hDepEqBy : 0 ≤ G + c * (N + 1) + c * S * (2 * S / e) := by positivity
  have hnum : d * (G + c * (N + 1) + c * S * (2 * S / e)) ≤ 400 * Q ^ 7 := by
    have := mul_le_mul (show d ≤ Q by linarith) hinner hDepEqBy hAevalGtElim.le
    have h7 : Q * (400 * Q ^ 6) = 400 * Q ^ 7 := by ring
    linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hden : Q ^ 16 / 104 ≤ K * Λ := by
    have hValueNonneg_27 : Q ^ 20 ≤ Λ := hΛ
    have hKQ : 1 / (104 * Q ^ 4) ≤ K := by
      rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 ≤ e ^ 2 * Q ^ 2 := by
        calc (1 : ℝ) ≤ (e * Q) ^ 2 := one_le_pow₀ hAddEquivIdentity
          _ = e ^ 2 * Q ^ 2 := by ring
      linarith only [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 104 * Q ^ 2 by positivity), extInProof_25]
    calc Q ^ 16 / 104 = 1 / (104 * Q ^ 4) * Q ^ 20 := by field_simp
      _ ≤ K * Λ := mul_le_mul hKQ hValueNonneg_27 (by positivity) hK0.le
  have hDenEqFinitePlace : 0 < Q ^ 16 / 104 := by positivity
  have infinitePlaceInProof_41 : d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) ≤ 400 * Q ^ 7 / (Q ^ 16 / 104) :=
    div_le_div₀ (by positivity) hnum hDenEqFinitePlace hden
  have hfin : 400 * Q ^ 7 / (Q ^ 16 / 104) ≤ 1 / 2 := by
    rw [div_le_iff₀ hDenEqFinitePlace]
    have h9Impl : (10 : ℝ) ^ 36 ≤ Q ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ Q ^ 9 := pow_le_pow_left₀ (by norm_num) hMapSubLeIdentity 9
    have expInProof_148 : Q ^ 16 = Q ^ 7 * Q ^ 9 := by ring
    rw [expInProof_148]
    have h7 : 0 < Q ^ 7 := by positivity
    have hB : (83200 : ℝ) ≤ Q ^ 9 := le_trans (by norm_num) h9Impl
    have hm := mul_le_mul_of_nonneg_left hB h7.le
    linarith
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.HcsSetIntegralNonnegTheory
