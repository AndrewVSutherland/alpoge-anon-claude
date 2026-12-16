module

public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.PowEqZeroIffSqrtNonnegTheory

open ZeroFreeHalfPlane ArithmeticProofFramework RadialMetricAction

theorem distBound_86 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (x y : w.A.M.F) : radius x ≤ dist x y + radius y := by
  have h1 := integrableOnEqIoi x y
  have h2 := (abs_le.mp (matrixLeMul x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := valueNonneg x
  have h5 := valueNonneg y
  nlinarith [sq_nonneg (radius x - radius y - dist x y), sq_nonneg (radius x - radius y + dist x y)]

theorem xLeSqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem addLePow_81 {T G σ' R k : ℝ} (coefficientNormInProof : 1 ≤ T) (hIndepGt : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (hR0Impl : 0 ≤ R)
    (hR : R ≤ G ^ 7) : (k + 1) * R ≤ 2 * (σ' * G * T) ^ 8 := by
  have hG1Impl : 1 ≤ G := coefficientNormInProof.trans hIndepGt
  have h2 : k + 1 ≤ 2 * T := by linarith
  have e1 : G ^ 7 ≤ G ^ 8 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have e2 : T ≤ T ^ 8 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have e3Impl : (1 : ℝ) ≤ σ' ^ 8 := one_le_pow₀ hσ
  have e4 : G ^ 7 * T ≤ σ' ^ 8 * G ^ 8 * T ^ 8 := by
    have a := mul_le_mul e1 e2 (by linarith) (pow_nonneg (by linarith) _)
    have b := mul_le_mul_of_nonneg_right e3Impl
      (mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ G) 8) (pow_nonneg (by linarith : (0 : ℝ) ≤ T) 8))
    have e5 : σ' ^ 8 * G ^ 8 * T ^ 8 = σ' ^ 8 * (G ^ 8 * T ^ 8) := by ring
    linarith
  calc (k + 1) * R ≤ (2 * T) * G ^ 7 := mul_le_mul h2 hR hR0Impl (by linarith)
    _ = 2 * (G ^ 7 * T) := by ring
    _ ≤ 2 * (σ' ^ 8 * G ^ 8 * T ^ 8) := by linarith
    _ = 2 * (σ' * G * T) ^ 8 := by ring

theorem divisorsImageLePow_4 {T G σ' hi k divisorsImage : ℝ} (coefficientNormInProof : 1 ≤ T) (hIndepGt : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (hk0Impl : 0 ≤ k)
    (hsh : σ' + hi ≤ k * σ') (hAddNonneg : 0 ≤ σ' + hi) (h : divisorsImage ≤ (k + 1) * ((σ' + hi) * G ^ 20)) :
    divisorsImage ≤ 4 * (σ' * G * T) ^ 23 := by
  have hG1Impl : 1 ≤ G := coefficientNormInProof.trans hIndepGt
  have algebraMapInProof_146 : 0 ≤ σ' := by linarith
  have h2 : k + 1 ≤ 2 * T := by linarith
  have h3 : σ' + hi ≤ σ' * T := hsh.trans (by nlinarith)
  have e1 : σ' ≤ σ' ^ 23 := le_self_pow₀ hσ (by norm_num)
  have e3Impl : G ^ 20 * T ^ 2 ≤ G ^ 23 * T ^ 23 :=
    mul_le_mul (pow_le_pow_right₀ hG1Impl (by norm_num)) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have h4 : σ' * G ^ 20 * T ^ 2 ≤ (σ' * G * T) ^ 23 := by
    calc σ' * G ^ 20 * T ^ 2 = σ' * (G ^ 20 * T ^ 2) := by ring
      _ ≤ σ' ^ 23 * (G ^ 23 * T ^ 23) :=
          mul_le_mul e1 e3Impl (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) (pow_nonneg algebraMapInProof_146 _)
      _ = (σ' * G * T) ^ 23 := by ring
  have h5 : 0 ≤ (σ' * G * T) ^ 23 := pow_nonneg (mul_nonneg (mul_nonneg algebraMapInProof_146 (by linarith)) (by linarith)) _
  calc divisorsImage ≤ (k + 1) * ((σ' + hi) * G ^ 20) := h
    _ ≤ (2 * T) * ((σ' * T) * G ^ 20) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _))
          (mul_nonneg hAddNonneg (pow_nonneg (by linarith) _)) (by linarith)
    _ = 2 * (σ' * G ^ 20 * T ^ 2) := by ring
    _ ≤ 4 * (σ' * G * T) ^ 23 := by linarith

theorem addLeLog_18 {k c cs cp : ℕ} {m Θ hi CoprimeSupportSupMatrixToEData oneLeMulOfOneLeOfOneLe : ℝ} (hk3 : 3 ≤ k) (hc : 1000 ≤ c) (hPl : 2 * cp ≤ cs)
    (hhi : 0 ≤ hi) (hValueNonneg_106 : 0 ≤ oneLeMulOfOneLeOfOneLe) (hMBound_6 : m ≤ Θ) (hm0 : 0 ≤ m) (hOneStrictBound_2 : 0 < cs → 1 ≤ Θ)
    (hNLePow_3 : oneLeMulOfOneLeOfOneLe ^ 2 ≤ 4 * (cs : ℝ) * (m + Θ + 1)) :
    14 * ((k : ℝ) + 1) * oneLeMulOfOneLeOfOneLe + 2 * (cp : ℝ) ≤ c * Θ ^ 2 * ((cs : ℝ) * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + k)) / 2 := by
  have hAddEqHk : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hIsDiscreteValuationRing : (2 : ℝ) * cp ≤ cs := by exact_mod_cast hPl
  have hSqrtEqMulNonneg : 0 ≤ hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) := mul_nonneg hhi (Real.sqrt_nonneg _)
  have hLeTransIdentity_18 : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  rcases Nat.eq_zero_or_pos cs with h0 | hpos
  · have hV : oneLeMulOfOneLeOfOneLe ^ 2 ≤ 0 := by
      have := hNLePow_3
      rw [h0, Nat.cast_zero, mul_zero, zero_mul] at this
      exact this
    have hPowEqZeroIffIdentity : oneLeMulOfOneLeOfOneLe = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp (le_antisymm hV (sq_nonneg _))
    have hcp : cp = 0 := by omega
    rw [hPowEqZeroIffIdentity, hcp, h0]; simp
  · have hΘ : 1 ≤ Θ := hOneStrictBound_2 hpos
    have hCardIdentity_9 : (1 : ℝ) ≤ cs := by exact_mod_cast hpos
    set V : ℝ := 4 * (cs : ℝ) * (m + Θ + 1) with hVdef
    have hV1 : 1 ≤ V := by
      have := one_le_mul_of_one_le_of_one_le hCardIdentity_9 (by linarith : (1 : ℝ) ≤ m + Θ + 1)
      rw [hVdef]; linarith
    have hVV : V ≤ V ^ 2 := by
      have := mul_le_mul_of_nonneg_left hV1 (by linarith : (0 : ℝ) ≤ V)
      rw [sq]; linarith
    have hPowNonneg_6 : oneLeMulOfOneLeOfOneLe ≤ V := xLeSqrt hValueNonneg_106 (by linarith) (hNLePow_3.trans hVV)
    have hTBound_3 : Θ ≤ Θ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hΘ (by linarith : (0 : ℝ) ≤ Θ)
      rw [sq]; linarith
    have hPowEqBy_184 : V ≤ 12 * (cs : ℝ) * Θ ^ 2 := by
      have a := mul_le_mul_of_nonneg_left (by linarith : m + Θ + 1 ≤ 3 * Θ) (by positivity : (0 : ℝ) ≤ 4 * cs)
      have b := mul_le_mul_of_nonneg_left hTBound_3 (by positivity : (0 : ℝ) ≤ 12 * cs)
      rw [hVdef]; linarith
    have b1Impl : 14 * ((k : ℝ) + 1) * oneLeMulOfOneLeOfOneLe ≤ 14 * (2 * k) * (12 * (cs : ℝ) * Θ ^ 2) :=
      mul_le_mul (by linarith) (hPowNonneg_6.trans hPowEqBy_184) hValueNonneg_106 (by positivity)
    have b2Impl : (2 : ℝ) * cp ≤ 2 * k * cs * Θ ^ 2 := by
      have h1 : (1 : ℝ) ≤ k * Θ ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hΘ)
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs)
      linarith
    have b3Impl : (0 : ℝ) ≤ k * cs * Θ ^ 2 := by positivity
    have b4Impl : (0 : ℝ) ≤ c * Θ ^ 2 * cs * (hi * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData)) := mul_nonneg (by positivity) hSqrtEqMulNonneg
    have pointSubmoduleLePow := mul_le_mul_of_nonneg_right (by linarith : (676 : ℝ) ≤ c) b3Impl
    linarith

end ArtinLSeries.BoxTileEstimates.PowEqZeroIffSqrtNonnegTheory
