module
public import P.BoxTileEstimates.RationalApproximation.LogBound

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.AbsLeSqrtNegAbsLeTheory

theorem exceptionalLeLogHeight {G e N c : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hMulBound_25 : 10 * N ≤ G) (hc0 : 0 ≤ c) (hc : c ≤ G) :
    e * (N * G + c * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) ≤ G ^ 7 := by
  set M := N * (G + 2) with hM
  have hG1Impl : 1 ≤ G := by linarith
  have hG0Impl : 0 ≤ G := by linarith
  have hLe_116 : N ≤ G := by linarith
  have inlInr : 0 ≤ N := by linarith
  have hM1 : 1 ≤ M := by nlinarith
  have hMle : M ≤ 2 * G ^ 2 := by nlinarith
  have hq : 1 ≤ 2 * M / e := by rw [le_div_iff₀ he]; linarith
  have differentiableOnEqExp : Real.log (2 * M / e) ≤ 2 * M / e :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) he)).trans (by linarith)
  have h1 : e * (N * G) ≤ G ^ 2 := by nlinarith
  have hk : 0 ≤ c * N * M := by positivity
  have h2 : e * (c * N * M * Real.log (2 * M / e)) ≤ 2 * c * N * M ^ 2 := by
    have : e * (c * N * M * Real.log (2 * M / e)) ≤ e * (c * N * M * (2 * M / e)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left differentiableOnEqExp hk) he.le
    have heq : e * (c * N * M * (2 * M / e)) = 2 * c * N * M ^ 2 := by field_simp
    linarith
  have hM2 : M ^ 2 ≤ 4 * G ^ 4 := by nlinarith
  have cardInProof_126 : c * N ≤ G * G := mul_le_mul hc hLe_116 inlInr hG0Impl
  have h3 : 2 * c * N * M ^ 2 ≤ 8 * G ^ 6 := by
    have := mul_le_mul cardInProof_126 hM2 (sq_nonneg M) (by positivity)
    nlinarith
  have hMap_14 : 9 * G ^ 6 ≤ G ^ 7 := by
    have : 9 * G ^ 6 ≤ G * G ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show G * G ^ 6 = G ^ 7 by ring]
  have hPowEqPowLePowRight_158 : G ^ 2 ≤ G ^ 6 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hsplit : e * (N * G + c * N * M * Real.log (2 * M / e)) =
      e * (N * G) + e * (c * N * M * Real.log (2 * M / e)) := by ring
  rw [hsplit]
  linarith

theorem powBoundInProof_217 {G e N Λ d I : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hMulBound_25 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hd0Impl : 0 ≤ d) (hd : d ≤ G) (hI0 : 0 ≤ I)
    (hI : e * I ≤ G ^ 7) :
    d * (8 * (N * (G + 2)) * N ^ 3 * I) / (e / 4) ^ 3 ≤ Λ := by
  set M := N * (G + 2) with hM
  have hG1Impl : 1 ≤ G := by linarith
  have hG0Impl : 0 ≤ G := by linarith
  have hLe_116 : N ≤ G := by linarith
  have inlInr : 0 ≤ N := by linarith
  have hMle : M ≤ 2 * G ^ 2 := by nlinarith
  have hM0Impl : 0 ≤ M := by positivity
  have hPowBound_4 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ inlInr hLe_116 3
  have hMulBound_28 : d * M ≤ G * (2 * G ^ 2) := mul_le_mul hd hMle hM0Impl hG0Impl
  have hPowEqBy_763 : d * M * N ^ 3 ≤ 2 * G ^ 6 := by
    have := mul_le_mul hMulBound_28 hPowBound_4 (by positivity) (by positivity)
    nlinarith
  have hL : e ^ 4 * (d * (8 * M * N ^ 3 * I) / (e / 4) ^ 3) = 512 * (d * M * N ^ 3) * (e * I) := by
    field_simp; ring
  have hR : 512 * (d * M * N ^ 3) * (e * I) ≤ 512 * (2 * G ^ 6) * G ^ 7 := by
    have h0 : 0 ≤ e * I := mul_nonneg he.le hI0
    have := mul_le_mul hPowEqBy_763 hI h0 (by positivity)
    nlinarith
  have hPowEqLeRfl_2 : 1024 * G ^ 13 ≤ G ^ 20 := by
    have h7 : (1024 : ℝ) ≤ G ^ 7 :=
      calc (1024 : ℝ) ≤ 100 ^ 7 := by norm_num
        _ ≤ G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
    have := mul_le_mul_of_nonneg_right h7 (pow_nonneg hG0Impl 13)
    nlinarith [show G ^ 7 * G ^ 13 = G ^ 20 by ring]
  have hPowEqPowLeOne_3 : e ^ 16 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have logSc : e ^ 4 * (G / e) ^ 20 = G ^ 20 / e ^ 16 := by field_simp
  have hPowEqPowLePowLeft_2 : G ^ 20 ≤ G ^ 20 / e ^ 16 := by
    rw [le_div_iff₀ (pow_pos he 16)]
    exact mul_le_of_le_one_right (pow_nonneg hG0Impl 20) hPowEqPowLeOne_3
  have hBijectiveKerEqSpanEq : 0 < e ^ 4 := pow_pos he 4
  have key : e ^ 4 * (d * (8 * M * N ^ 3 * I) / (e / 4) ^ 3) ≤ e ^ 4 * Λ := by
    rw [hL]
    calc 512 * (d * M * N ^ 3) * (e * I) ≤ 512 * (2 * G ^ 6) * G ^ 7 := hR
      _ = 1024 * G ^ 13 := by ring
      _ ≤ G ^ 20 := hPowEqLeRfl_2
      _ ≤ G ^ 20 / e ^ 16 := hPowEqPowLePowLeft_2
      _ = e ^ 4 * (G / e) ^ 20 := logSc.symm
      _ ≤ e ^ 4 * Λ := mul_le_mul_of_nonneg_left hΛ hBijectiveKerEqSpanEq.le
  exact le_of_mul_le_mul_left key hBijectiveKerEqSpanEq

theorem powBoundInProof_421 {G e N Λ B d c I : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hMulBound_25 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hB : B ^ 2 ≤ Λ) (hd0Impl : 0 ≤ d) (hd : d ≤ G)
    (hc0 : 0 ≤ c) (hc : c ≤ G) (hI0 : 0 ≤ I) (hI : e * I ≤ G ^ 7) :
    d * (B + I + c * (2 * (N * (G + 2)) + 1) * (2 * (2 * (N * (G + 2)) + 1) / (e / 64))) /
      (e ^ 2 / (512 * (2 * (N * (G + 2)) + 1)) * Λ) ≤ 1 / 10 := by
  set M := N * (G + 2) with hM
  set T := 2 * M + 1 with hT
  set W := c * T * (2 * T / (e / 64)) with hW
  have hG1Impl : 1 ≤ G := by linarith
  have hG0Impl : 0 ≤ G := by linarith
  have hLe_116 : N ≤ G := by linarith
  have inlInr : 0 ≤ N := by linarith
  have hMle : M ≤ 2 * G ^ 2 := by nlinarith
  have hM0Impl : 0 ≤ M := by positivity
  have hT0Impl : 0 < T := by linarith
  have hTleImpl : T ≤ 5 * G ^ 2 := by nlinarith
  have heW : e * W = 128 * c * T ^ 2 := by rw [hW]; field_simp; ring
  have hT2Impl : T ^ 2 ≤ 25 * G ^ 4 := by nlinarith
  have hcTImpl : c * T ^ 2 ≤ G * (25 * G ^ 4) := mul_le_mul hc hT2Impl (sq_nonneg T) hG0Impl
  have hPowEqBy_471 : 3200 * G ^ 5 ≤ G ^ 7 := by
    have hG2Impl : (3200 : ℝ) ≤ G ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hG2Impl (pow_nonneg hG0Impl 5)
    nlinarith [show G ^ 2 * G ^ 5 = G ^ 7 by ring]
  have heW' : e * W ≤ G ^ 7 := by nlinarith
  have hPolynomialGtAlgebraMap : 0 ≤ e * W := by rw [heW]; positivity
  have hLtOfLtOfLeIdentity_4 : 0 < Λ := lt_of_lt_of_le (pow_pos (div_pos (by linarith) he) 20) hΛ
  set s := Real.sqrt Λ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = Λ := Real.sq_sqrt hLtOfLtOfLeIdentity_4.le
  have hBs : |B| ≤ s := Real.abs_le_sqrt hB
  have hQ : (G / e) ^ 10 ≤ s := by
    have h1 := Real.sqrt_le_sqrt hΛ
    rwa [show (G / e) ^ 20 = ((G / e) ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
  have hY : G ^ 10 ≤ e ^ 2 * s := by
    have logSc : G ^ 10 = e ^ 10 * (G / e) ^ 10 := by field_simp
    have hMulLeMulOfNonnegLeftIdentity_6 : e ^ 10 ≤ e ^ 2 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    calc G ^ 10 = e ^ 10 * (G / e) ^ 10 := logSc
      _ ≤ e ^ 2 * (G / e) ^ 10 := mul_le_mul_of_nonneg_right hMulLeMulOfNonnegLeftIdentity_6 (by positivity)
      _ ≤ e ^ 2 * s := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hXY : e ^ 2 * s ≤ e * s := by
    have : e ^ 2 ≤ e := by nlinarith
    exact mul_le_mul_of_nonneg_right this hs0
  have hSubNeSubNeZero_6 : G ^ 10 ≤ e * s := hY.trans hXY
  have hClosedBallMembership : 0 ≤ e * s := mul_nonneg he.le hs0
  have hbasisInl : e * B ≤ e * s := mul_le_mul_of_nonneg_left ((le_abs_self B).trans hBs) he.le
  have hBg : -(e * s) ≤ e * B := by
    have h : -s ≤ B := by linarith [neg_abs_le B]
    calc -(e * s) = e * (-s) := by ring
      _ ≤ e * B := mul_le_mul_of_nonneg_left h he.le
  have hMulEqMulNonneg_34 : 0 ≤ e * I := mul_nonneg he.le hI0
  have hP : e * B + e * I + e * W ≤ e * s + 2 * G ^ 7 := by linarith only [hbasisInl, hI, heW']
  have hdT : d * (5120 * T) ≤ 25600 * G ^ 3 := by
    have h := mul_le_mul hd (show 5120 * T ≤ 5120 * (5 * G ^ 2) by linarith) (by linarith) hG0Impl
    exact h.trans (le_of_eq (by ring))
  have hMulIdentity_334 : 0 ≤ d * (5120 * T) := by positivity
  have coefficientNormInProof_5 : (102400 : ℝ) ≤ G ^ 7 :=
    calc (102400 : ℝ) ≤ 100 ^ 7 := by norm_num
      _ ≤ G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
  have hG3 : 1 ≤ G ^ 3 := one_le_pow₀ hG1Impl
  have hPowEqLeTrans_13 : 102400 * G ^ 3 ≤ G ^ 10 := by
    have := mul_le_mul_of_nonneg_right coefficientNormInProof_5 (pow_nonneg hG0Impl 3)
    linarith only [this, show G ^ 7 * G ^ 3 = G ^ 10 by ring]
  have uniformPoints : (102400 : ℝ) ≤ e * s := by linarith only [hPowEqLeTrans_13, hG3, hSubNeSubNeZero_6]
  have hfin : (25600 * G ^ 3) * (e * s + 2 * G ^ 7) ≤ (e * s) * G ^ 10 := by
    have a1 : (e * s) * (51200 * G ^ 3) ≤ (e * s) * (G ^ 10 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hPowEqLeTrans_13]) hClosedBallMembership
    have a2 : 51200 * G ^ 10 ≤ (e * s) / 2 * G ^ 10 :=
      mul_le_mul_of_nonneg_right (by linarith only [uniformPoints]) (by positivity)
    have a3 : (e * s) * (25600 * G ^ 3) ≤ (e * s) * (51200 * G ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith only [hG3]) hClosedBallMembership
    have e1 : (25600 * G ^ 3) * (e * s + 2 * G ^ 7) = (e * s) * (25600 * G ^ 3) + 51200 * G ^ 10 := by ring
    have e2 : (e * s) * (G ^ 10 / 2) + (e * s) / 2 * G ^ 10 = (e * s) * G ^ 10 := by ring
    rw [e1]
    linarith only [a1, a2, a3, e2]
  have key : e * (d * (B + I + W) * (5120 * T)) ≤ e * (e ^ 2 * Λ) := by
    calc e * (d * (B + I + W) * (5120 * T)) = (d * (5120 * T)) * (e * B + e * I + e * W) := by ring
      _ ≤ (d * (5120 * T)) * (e * s + 2 * G ^ 7) := mul_le_mul_of_nonneg_left hP hMulIdentity_334
      _ ≤ (25600 * G ^ 3) * (e * s + 2 * G ^ 7) :=
          mul_le_mul_of_nonneg_right hdT (by positivity)
      _ ≤ (e * s) * G ^ 10 := hfin
      _ ≤ (e * s) * (e ^ 2 * s) := mul_le_mul_of_nonneg_left hY hClosedBallMembership
      _ = e * (e ^ 2 * Λ) := by rw [← hss]; ring
  have hmainImpl : d * (B + I + W) * (5120 * T) ≤ e ^ 2 * Λ := le_of_mul_le_mul_left key he
  have hD : 0 < e ^ 2 / (512 * T) * Λ := mul_pos (div_pos (pow_pos he 2) (by linarith)) hLtOfLtOfLeIdentity_4
  rw [div_le_iff₀ hD]
  have hreImpl : 1 / 10 * (e ^ 2 / (512 * T) * Λ) = e ^ 2 * Λ / (5120 * T) := by field_simp; ring
  rw [hreImpl, le_div_iff₀ (by linarith)]
  linarith [hmainImpl]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.AbsLeSqrtNegAbsLeTheory
