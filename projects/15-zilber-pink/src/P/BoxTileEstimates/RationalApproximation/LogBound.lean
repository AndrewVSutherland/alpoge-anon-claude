module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

theorem addLeSqrt {r r₁ N z e e' : ℝ} (hr₁ : 0 ≤ r₁) (hRBound_7 : r₁ ≤ r) (hSqrtBound_12 : r₁ ≤ Real.sqrt (N * z))
    (hN : 1 ≤ N) (hz : 1 ≤ z) (he : 0 < e) (he1 : e ≤ 1 / 100) (hNe : N * e ≤ 1 / 10) (he'0 : 0 ≤ e')
    (heImpl : e' ≤ 1) : r₁ + (2 * e' + 63 * N * e) ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * N ^ 2 * (e' + e) * z) := by
  have reflInProof_9 : 1 ≤ N * z := by nlinarith
  have hsq : Real.sqrt (N * z) ≤ N * z := by
    calc Real.sqrt (N * z) ≤ Real.sqrt ((N * z) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N * z := Real.sqrt_sq (by linarith)
  have hr₁' : r₁ ≤ N * z := hSqrtBound_12.trans hsq
  have hc0 : 0 ≤ 2 * e' + 63 * N * e := by positivity
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have h1 : r₁ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₁ hRBound_7 2
  have h2 : r₁ * (2 * e' + 63 * N * e) ≤ (N * z) * (2 * e' + 63 * N * e) :=
    mul_le_mul_of_nonneg_right hr₁' hc0
  have hSubringIdentity_12 : 0 ≤ z * e' := by positivity
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hPowIdentity_485 : 1 ≤ N ^ 2 * z := by nlinarith
  have hA : N * (z * e') ≤ N ^ 2 * (z * e') := mul_le_mul_of_nonneg_right hNN hSubringIdentity_12
  have hB1 : e' * e' ≤ 1 * e' := mul_le_mul_of_nonneg_right heImpl he'0
  have hB2 : 1 * e' ≤ (N ^ 2 * z) * e' := mul_le_mul_of_nonneg_right hPowIdentity_485 he'0
  have hcomapImpl : e * e ≤ z * e := mul_le_mul_of_nonneg_right (by linarith) he.le
  have hC : N ^ 2 * (e * e) ≤ N ^ 2 * (z * e) := mul_le_mul_of_nonneg_left hcomapImpl (by positivity)
  have hD1 : (N * e') * e ≤ (N * e') * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hD2Impl : N * e' ≤ (N ^ 2 * z) * e' := by
    have : N ≤ N ^ 2 * z := by nlinarith
    exact mul_le_mul_of_nonneg_right this he'0
  have hNormEqLtOfLeOfLt_3 : 0 ≤ N ^ 2 * z * e' := by positivity
  have hExpIdentity_7 : 0 ≤ N ^ 2 * z * e := by positivity
  nlinarith

theorem logBound_53 {G e N Λ : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hMulBound_25 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) /
      (e / 4) ^ 3 ≤ Λ := by
  set S' := N * (G + 2) with hS'
  have hG1Impl : 1 ≤ G := by linarith
  have hLe_116 : N ≤ G := by linarith
  have inlInr : 0 ≤ N := by linarith
  have hHSIdentity : 0 < S' := by positivity
  have hMatrixEqBy_10 : S' ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right hLe_116 (by linarith)
    nlinarith
  have hq : 1 ≤ 2 * S' / e := by
    rw [le_div_iff₀ he]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * S' / e) := Real.log_nonneg hq
  have differentiableOnEqExp : Real.log (2 * S' / e) ≤ 2 * S' / e :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  set I := N * G + 2000 * N * S' * Real.log (2 * S' / e) with hI
  have hI0 : 0 ≤ I := by positivity
  have hinner : e * I ≤ 16001 * G ^ 5 := by
    have h1 : e * (N * G) ≤ G ^ 5 := by
      have : e * (N * G) ≤ 1 * (G * G) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hLe_116 (by linarith)) (by positivity) (by norm_num)
      have hG2Impl : G * G ≤ G ^ 5 := by
        have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ hG1Impl (by norm_num)
        nlinarith
      linarith
    have h2 : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ 4000 * N * S' ^ 2 := by
      have : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ e * (2000 * N * S' * (2 * S' / e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)) he.le
      calc _ ≤ e * (2000 * N * S' * (2 * S' / e)) := this
        _ = 4000 * N * S' ^ 2 := by field_simp; ring
    have h3 : 4000 * N * S' ^ 2 ≤ 16000 * G ^ 5 := by
      have hS2 : S' ^ 2 ≤ 4 * G ^ 4 := by nlinarith
      have : N * S' ^ 2 ≤ G * (4 * G ^ 4) := mul_le_mul hLe_116 hS2 (by positivity) (by linarith)
      nlinarith
    calc e * I = e * (N * G) + e * (2000 * N * S' * Real.log (2 * S' / e)) := by rw [hI]; ring
      _ ≤ 16001 * G ^ 5 := by linarith
  have hpre : 8 * S' * N ^ 3 ≤ 16 * G ^ 5 := by
    have hPowBound_4 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ inlInr hLe_116 3
    have : S' * N ^ 3 ≤ (2 * G ^ 2) * G ^ 3 := mul_le_mul hMatrixEqBy_10 hPowBound_4 (by positivity) (by positivity)
    nlinarith
  have logSc : G ^ 20 ≤ Λ * e ^ 4 := by
    have hie : 1 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    have h1 : (G / e) ^ 20 * e ^ 4 = G ^ 20 * (1 / e) ^ 16 := by field_simp
    have h2 : G ^ 20 ≤ G ^ 20 * (1 / e) ^ 16 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hie)
    have h3 : (G / e) ^ 20 * e ^ 4 ≤ Λ * e ^ 4 := mul_le_mul_of_nonneg_right hΛ (by positivity)
    linarith
  have hPowEqLeTrans_13 : (10 : ℝ) ^ 20 ≤ G ^ 10 := by
    calc (10 : ℝ) ^ 20 = (100 : ℝ) ^ 10 := by norm_num
      _ ≤ G ^ 10 := pow_le_pow_left₀ (by norm_num) hG 10
  have hbig : 16 * G ^ 5 * (16001 * G ^ 5) * 64 ≤ Λ * e ^ 4 := by
    have : 16 * G ^ 5 * (16001 * G ^ 5) * 64 = 16385024 * G ^ 10 := by ring
    have memComplSingletonIff : G ^ 20 = G ^ 10 * G ^ 10 := by ring
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hprodImpl : (8 * S' * N ^ 3 * I) * e ≤ 16 * G ^ 5 * (16001 * G ^ 5) := by
    have := mul_le_mul hpre hinner (by positivity) (by positivity)
    calc (8 * S' * N ^ 3 * I) * e = 8 * S' * N ^ 3 * (e * I) := by ring
      _ ≤ _ := this
  have hfin : (8 * S' * N ^ 3 * I) * e ≤ (Λ * (e / 4) ^ 3) * e := by
    have : (Λ * (e / 4) ^ 3) * e = Λ * e ^ 4 / 64 := by ring
    rw [this]; linarith
  exact le_of_mul_le_mul_right hfin he

theorem logBound_102 {G e N Λ B : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hMulBound_25 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hB : B ^ 2 ≤ Λ) :
    (B + (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) +
        2000 * (2 * (N * (G + 2)) + 1) * (2 * (2 * (N * (G + 2)) + 1) / (e / 64))) /
      (e ^ 2 / (512 * (2 * (N * (G + 2)) + 1)) * Λ) ≤ 1 / 10 := by
  set M := N * (G + 2) with hM
  set T := 2 * M + 1 with hT
  set I := N * G + 2000 * N * M * Real.log (2 * M / e) with hI
  set W := 2000 * T * (2 * T / (e / 64)) with hW
  have he0 : e ≠ 0 := he.ne'
  have hG1Impl : 1 ≤ G := by linarith
  have hG0Impl : 0 ≤ G := by linarith
  have hLe_116 : N ≤ G := by linarith
  have inlInr : 0 ≤ N := by linarith
  have hM1 : 1 ≤ M := by
    have := mul_le_mul hN (show (1 : ℝ) ≤ G + 2 by linarith) zero_le_one inlInr
    linarith
  have liftInProof_38 : 2 * G ≤ G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ G by linarith) hG0Impl
    linarith
  have hMle : M ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right hLe_116 (by linarith)
    linarith
  have hT0Impl : 0 < T := by linarith
  have hTleImpl : T ≤ 5 * G ^ 2 := by linarith
  have hq : 1 ≤ 2 * M / e := by rw [le_div_iff₀ he]; linarith
  have hLogNonneg : 0 ≤ Real.log (2 * M / e) := Real.log_nonneg hq
  have differentiableOnEqExp : Real.log (2 * M / e) ≤ 2 * M / e :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) he)).trans (by linarith)
  have hIe : e * I ≤ 16001 * G ^ 5 := by
    have h1 : e * (N * G) ≤ G ^ 5 := by
      have hMulEqMulLeMulOfNonnegRight_19 : N * G ≤ G * G := mul_le_mul_of_nonneg_right hLe_116 hG0Impl
      have hPowEqPowLePowRight_159 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ hG1Impl (by norm_num)
      have : e * (N * G) ≤ 1 * (N * G) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg inlInr hG0Impl)
      linarith
    have h2 : e * (2000 * N * M * Real.log (2 * M / e)) ≤ 4000 * N * M ^ 2 := by
      have hk : 0 ≤ 2000 * N * M := mul_nonneg (mul_nonneg (by norm_num) inlInr) (by linarith)
      have : e * (2000 * N * M * Real.log (2 * M / e)) ≤ e * (2000 * N * M * (2 * M / e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left differentiableOnEqExp hk) he.le
      have heq : e * (2000 * N * M * (2 * M / e)) = 4000 * N * M ^ 2 := by
        field_simp <;> ring
      linarith
    have h3 : 4000 * N * M ^ 2 ≤ 16000 * G ^ 5 := by
      have hM2 : M ^ 2 ≤ (2 * G ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hMle 2
      have hLeOfDvdIdentity_3 : M ^ 2 ≤ 4 * G ^ 4 := by linarith
      have : N * M ^ 2 ≤ G * (4 * G ^ 4) := mul_le_mul hLe_116 hLeOfDvdIdentity_3 (by positivity) hG0Impl
      linarith
    have hsplit : e * I = e * (N * G) + e * (2000 * N * M * Real.log (2 * M / e)) := by
      rw [hI]; ring
    linarith
  have heW : e * W = 256000 * T ^ 2 := by
    rw [hW]; field_simp <;> ring
  have hLtOfLtOfLeIdentity_4 : 0 < Λ := lt_of_lt_of_le (pow_pos (div_pos (by linarith) he) 20) hΛ
  set s := Real.sqrt Λ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = Λ := Real.sq_sqrt hLtOfLtOfLeIdentity_4.le
  have hBs : B ≤ s := (le_abs_self B).trans (Real.abs_le_sqrt hB)
  have hQ : (G / e) ^ 10 ≤ s := by
    have h1 := Real.sqrt_le_sqrt hΛ
    rwa [show (G / e) ^ 20 = ((G / e) ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
  have hY : G ^ 10 ≤ e ^ 2 * s := by
    have logSc : G ^ 10 = e ^ 10 * (G / e) ^ 10 := by
      field_simp
    have hMulLeMulOfNonnegLeftIdentity_6 : e ^ 10 ≤ e ^ 2 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    calc G ^ 10 = e ^ 10 * (G / e) ^ 10 := logSc
      _ ≤ e ^ 2 * (G / e) ^ 10 := mul_le_mul_of_nonneg_right hMulLeMulOfNonnegLeftIdentity_6 (by positivity)
      _ ≤ e ^ 2 * s := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hClosedBallMembership : 0 ≤ e * s := mul_nonneg he.le hs0
  have hXY : e ^ 2 * s ≤ e * s := by
    have : e ^ 2 ≤ e := by
      have h := mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith) he.le
      linarith
    exact mul_le_mul_of_nonneg_right this hs0
  have hSubNeSubNeZero_6 : G ^ 10 ≤ e * s := hY.trans hXY
  have hP : e * B + e * I + e * W ≤ e * s + 6416001 * G ^ 5 := by
    have h1 : e * B ≤ e * s := mul_le_mul_of_nonneg_left hBs he.le
    have hT2Impl : T ^ 2 ≤ (5 * G ^ 2) ^ 2 := pow_le_pow_left₀ hT0Impl.le hTleImpl 2
    have hPowEqPowLePowRight_60 : G ^ 4 ≤ G ^ 5 := pow_le_pow_right₀ hG1Impl (by norm_num)
    linarith
  have mvPolynomialInProof_45 : 0 ≤ G ^ 5 := pow_nonneg hG0Impl 5
  have hstep1 : (e * B + e * I + e * W) * (5120 * T) ≤ (e * s + 6416001 * G ^ 5) * (5120 * T) :=
    mul_le_mul_of_nonneg_right hP (by linarith)
  have hstep2 : (e * s + 6416001 * G ^ 5) * (5120 * T) ≤ (e * s + 6416001 * G ^ 5) * (5120 * (5 * G ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hMap_15 : (51200 : ℝ) ≤ G ^ 8 :=
    calc (51200 : ℝ) ≤ 100 ^ 8 := by norm_num
      _ ≤ G ^ 8 := pow_le_pow_left₀ (by norm_num) hG 8
  have hPowEqLeRfl_2 : (328499251200 : ℝ) ≤ G ^ 13 :=
    calc (328499251200 : ℝ) ≤ 100 ^ 13 := by norm_num
      _ ≤ G ^ 13 := pow_le_pow_left₀ (by norm_num) hG 13
  have hcoordEach : 51200 * (G ^ 2 * (e * s)) ≤ G ^ 8 * (G ^ 2 * (e * s)) :=
    mul_le_mul_of_nonneg_right hMap_15 (mul_nonneg (sq_nonneg G) hClosedBallMembership)
  have NumberFieldLamCondition : 328499251200 * G ^ 7 ≤ G ^ 13 * G ^ 7 := mul_le_mul_of_nonneg_right hPowEqLeRfl_2 (pow_nonneg hG0Impl 7)
  have hscalarImpl : G ^ 10 * G ^ 10 ≤ G ^ 10 * (e * s) := mul_le_mul_of_nonneg_left hSubNeSubNeZero_6 (pow_nonneg hG0Impl 10)
  have key : e * ((B + I + W) * (5120 * T)) ≤ e * (e ^ 2 * Λ) :=
    calc e * ((B + I + W) * (5120 * T)) = (e * B + e * I + e * W) * (5120 * T) := by ring
      _ ≤ (e * s + 6416001 * G ^ 5) * (5120 * (5 * G ^ 2)) := hstep1.trans hstep2
      _ ≤ (e * s) * G ^ 10 := by linarith
      _ ≤ (e * s) * (e ^ 2 * s) := mul_le_mul_of_nonneg_left hY hClosedBallMembership
      _ = e * (e ^ 2 * Λ) := by rw [← hss]; ring
  have hmainImpl : (B + I + W) * (5120 * T) ≤ e ^ 2 * Λ := le_of_mul_le_mul_left key he
  have hD : 0 < e ^ 2 / (512 * T) * Λ := mul_pos (div_pos (pow_pos he 2) (by linarith)) hLtOfLtOfLeIdentity_4
  rw [div_le_iff₀ hD]
  have hreImpl : 1 / 10 * (e ^ 2 / (512 * T) * Λ) = e ^ 2 * Λ / (5120 * T) := by
    field_simp <;> ring
  rw [hreImpl, le_div_iff₀ (by linarith)]
  exact hmainImpl

end ZeroFreeHalfPlane
