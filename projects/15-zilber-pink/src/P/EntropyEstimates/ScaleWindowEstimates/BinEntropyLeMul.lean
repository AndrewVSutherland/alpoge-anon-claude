module
public import Mathlib

@[expose] public section

namespace ZeroFreeHalfPlane

theorem powLtOne {T G e Λ R' B' S K : ℝ} (hT : 100 ≤ T) (hIndepGt : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hR' : 0 ≤ R') (hPowBound_92 : R' ≤ 10 * T ^ 2 / e) (hB' : 0 ≤ B')
    (hAddBound_33 : B' ≤ 2000 * (T + 1)) (hS : S = G + R' + 2) (hK : K = e ^ 2 / (8 * S)) :
    1 / 10 + (G + B' + 2000 * S * (2 * S / e)) / (K * Λ) < 1 := by
  have hT0Impl : 0 < T := by linarith
  have hG0Impl : 0 < G := by linarith
  have hEBound : e * T ≤ 1 := by rwa [le_div_iff₀ hT0Impl] at he1
  have hE1Bound : e ≤ 1 := by nlinarith
  set Q := G / e with hQEqAdd
  have hBlockTriangularEqMatrix : T ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
  have hGLeLam : G ≤ Q := by rw [hQEqAdd, le_div_iff₀ he]; nlinarith
  have hLogLePow_16 : T * T ≤ Q := by
    rw [hQEqAdd, le_div_iff₀ he]; nlinarith
  have hMapSubLeIdentity : 10 ^ 4 ≤ Q := by nlinarith
  have hQ1Impl : 1 ≤ Q := by linarith
  have hAevalGtElim : 0 < Q := by linarith
  have hAddEquivIdentity : 1 ≤ e * Q := by rw [hQEqAdd, mul_div_cancel₀ _ he.ne']; linarith
  have hPowEqBy_250 : R' ≤ 10 * Q ^ 2 := by
    have h1 : 10 * T ^ 2 / e ≤ 10 * Q ^ 2 := by
      rw [div_le_iff₀ he]
      have : T ^ 2 ≤ Q * G := by nlinarith
      nlinarith
    linarith
  have hS0 : 0 < S := by rw [hS]; linarith
  have extInProof_25 : S ≤ 13 * Q ^ 2 := by rw [hS]; nlinarith
  have hnum : G + B' + 2000 * S * (2 * S / e) ≤ 10 ^ 6 * Q ^ 5 := by
    have h2 : 2000 * S * (2 * S / e) = 4000 * S ^ 2 * (1 / e) := by field_simp; ring
    have h3 : 1 / e ≤ Q := by rw [div_le_iff₀ he]; linarith
    have hS2 : S ^ 2 ≤ 169 * Q ^ 4 := by nlinarith
    have h4 : 4000 * S ^ 2 * (1 / e) ≤ 4000 * (169 * Q ^ 4) * Q := by
      have : 0 ≤ 1 / e := by positivity
      gcongr
    have hPowEqOneLePow_5 : Q ≤ Q ^ 5 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 5 := pow_le_pow_right₀ hQ1Impl (by norm_num)
    nlinarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hden : Q ^ 16 / 104 ≤ K * Λ := by
    have hValueNonneg_27 : Q ^ 20 ≤ Λ := hΛ
    have hKQ : 1 / (104 * Q ^ 4) ≤ K := by
      rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 1 ≤ e ^ 2 * Q ^ 2 := by nlinarith
      nlinarith
    calc Q ^ 16 / 104 = 1 / (104 * Q ^ 4) * Q ^ 20 := by field_simp
      _ ≤ K * Λ := mul_le_mul hKQ hValueNonneg_27 (by positivity) hK0.le
  have hDenEqFinitePlace : 0 < Q ^ 16 / 104 := by positivity
  have infinitePlaceInProof_41 : (G + B' + 2000 * S * (2 * S / e)) / (K * Λ) ≤ 10 ^ 6 * Q ^ 5 / (Q ^ 16 / 104) :=
    div_le_div₀ (by positivity) hnum hDenEqFinitePlace hden
  have hfin : 10 ^ 6 * Q ^ 5 / (Q ^ 16 / 104) ≤ 1 / 2 := by
    rw [div_le_iff₀ hDenEqFinitePlace]
    have h11Impl : (10 : ℝ) ^ 44 ≤ Q ^ 11 := by
      calc (10 : ℝ) ^ 44 = (10 ^ 4) ^ 11 := by norm_num
        _ ≤ Q ^ 11 := pow_le_pow_left₀ (by norm_num) hMapSubLeIdentity 11
    have expInProof_148 : Q ^ 16 = Q ^ 5 * Q ^ 11 := by ring
    rw [expInProof_148]
    have h5 : 0 < Q ^ 5 := by positivity
    have hB : (208000000 : ℝ) ≤ Q ^ 11 := le_trans (by norm_num) h11Impl
    have hm := mul_le_mul_of_nonneg_left hB h5.le
    linarith
  linarith

theorem binEntropyLeMul_2 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  have hsx : √x * √x = x := Real.mul_self_sqrt h0
  have logInProof_152 : Real.log x⁻¹ ≤ 2 * (√x)⁻¹ := by
    have hx' : x⁻¹ = ((√x)⁻¹) ^ 2 := by rw [inv_pow, Real.sq_sqrt h0]
    rw [hx', Real.log_pow]
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    push_cast
    linarith
  have hLogIdentity_3 : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hxs : x ≤ √x := by nlinarith
  have hb : Real.binEntropy x = x * Real.log x⁻¹ + (1 - x) * Real.log (1 - x)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, Real.log_inv, Real.log_inv]
    ring
  have ht1Impl : x * Real.log x⁻¹ ≤ 2 * √x := by
    have := mul_le_mul_of_nonneg_left logInProof_152 h0
    have he : x * (2 * (√x)⁻¹) = 2 * √x := by field_simp; nlinarith
    linarith
  have ht2Impl : (1 - x) * Real.log (1 - x)⁻¹ ≤ x := by
    have := mul_le_mul_of_nonneg_left hLogIdentity_3 (by linarith : (0 : ℝ) ≤ 1 - x)
    have hNeInProof : (1 - x) ≠ 0 := by linarith
    have he : (1 - x) * ((1 - x)⁻¹ - 1) = x := by rw [mul_sub, mul_inv_cancel₀ hNeInProof]; ring
    linarith
  linarith

end ZeroFreeHalfPlane
