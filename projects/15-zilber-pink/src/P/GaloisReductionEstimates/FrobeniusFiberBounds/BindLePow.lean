module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.SqrtZeroInvLeCommTheory

set_option maxHeartbeats 800000 in
theorem bindLePow {realInProof T β matrixInProof_19 k ε t lo bindInProof ny hLamEqLamSubmodule hNormIdentity_5 Or : ℝ} (hT : 100 ≤ realInProof) (hTe : T = realInProof ^ 30)
    (hβ : 0 < β) (isCoprimeAlgebraMap_2 : β ≤ matrixInProof_19) (hk : 0 ≤ k)
    (hOr : Or = k * matrixInProof_19 * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ)))
    (hε : β / (2 * realInProof) ≤ ε) (hLe_100 : ε ≤ β) (ht0Impl : 0 ≤ t) (ht : t ≤ β * realInProof ^ 3) (hLoNonneg_2 : 0 ≤ lo)
    (hlo : lo ≤ β * realInProof ^ 3) (hBindNonneg_2 : 0 ≤ bindInProof) (hBindLeSubmoduleZMod : bindInProof ≤ realInProof ^ (-145 : ℤ)) (hy0 : 0 ≤ ny)
    (hy : ny ^ 2 ≤ realInProof ^ 6) (hF0 : 0 ≤ hLamEqLamSubmodule) (hF : hLamEqLamSubmodule ^ 2 ≤ realInProof) (hValueNeZero_18 : 0 ≤ hNormIdentity_5) (hω : hNormIdentity_5 ^ 2 ≤ realInProof ^ 6 + 1) :
    t * bindInProof + 20 * β * T ^ (-20 : ℤ) + 4 * T ^ (-9 : ℤ) * (t * hLamEqLamSubmodule + ε * ny) +
      hNormIdentity_5 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) + 2 * ε * (20 * β * T ^ (-20 : ℤ) + Or / (k * matrixInProof_19) + lo * bindInProof +
        β * (ny + 1) * T ^ (-8 : ℤ) + β * Or / (k * matrixInProof_19 ^ 2) + t * hLamEqLamSubmodule * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / matrixInProof_19))) ≤
      ε * realInProof ^ (-31 : ℤ) := by
  have hu : 0 < realInProof := by linarith
  have hMatrixNonneg_3 : 0 < matrixInProof_19 := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  set v := realInProof⁻¹ with hvImpl
  have hv0Impl : 0 < v := inv_pos.mpr hu
  have huv : realInProof * v = 1 := mul_inv_cancel₀ hu.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [hvImpl, inv_le_comm₀ hu (by norm_num)]
    norm_num
    linarith
  have r : ∀ m n : ℕ, realInProof ^ m * v ^ (m + n) = v ^ n := fun m n => by
    rw [pow_add, ← mul_assoc, ← mul_pow, huv, one_pow, one_mul]
  have zModMatrix : ∀ m n : ℕ, m ≤ n → v ^ n ≤ v ^ m := fun m n h =>
    pow_le_pow_of_le_one hv0Impl.le (by linarith) h
  have hz : ∀ n : ℕ, realInProof ^ (-(n : ℤ)) = v ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, hvImpl, inv_pow]
  have submoduleMatrix_216 : ∀ n : ℕ, T ^ (-(n : ℤ)) = v ^ (30 * n) := fun n => by
    rw [hTe, zpow_neg, zpow_natCast, ← pow_mul, hvImpl, inv_pow]
  have hderivPowAt : T ^ (-8 : ℤ) = v ^ 240 := by
    rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, submoduleMatrix_216]
  have hPowLeT_3 : T ^ (-9 : ℤ) = v ^ 270 := by
    rw [show (-9 : ℤ) = -((9 : ℕ) : ℤ) by norm_num, submoduleMatrix_216]
  have hPowEqLeTrans_4 : T ^ (-20 : ℤ) = v ^ 600 := by
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, submoduleMatrix_216]
  have h31 : realInProof ^ (-31 : ℤ) = v ^ 31 := by
    rw [show (-31 : ℤ) = -((31 : ℕ) : ℤ) by norm_num, hz]
  have hBindEqBy_3 : bindInProof ≤ v ^ 145 := by
    rw [show (-145 : ℤ) = -((145 : ℕ) : ℤ) by norm_num, hz] at hBindLeSubmoduleZMod
    exact hBindLeSubmoduleZMod
  have hT2Impl : T ^ 2 = realInProof ^ 60 := by rw [hTe]; ring
  have hsTImpl : √T = realInProof ^ 15 := by
    rw [hTe, show realInProof ^ 30 = (realInProof ^ 15) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hT2Impl, hPowLeT_3, hderivPowAt, hsTImpl] at hOr
  rw [hPowEqLeTrans_4, hPowLeT_3, hderivPowAt, h31]
  have hSqrtSq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at this
  have h1 : 1 ≤ realInProof ^ 3 := one_le_pow₀ (by linarith)
  have hny : ny ≤ realInProof ^ 3 := hSqrtSq _ _ hy0 (by positivity) (by nlinarith)
  have hAddBound_16 : hLamEqLamSubmodule ≤ realInProof := hSqrtSq _ _ hF0 hu.le (by nlinarith)
  have hSubringBound_4 : hNormIdentity_5 ≤ 2 * realInProof ^ 3 := hSqrtSq _ _ hValueNeZero_18 (by positivity) (by nlinarith)
  have hSubringIdentity_16 : ny + 1 ≤ 2 * realInProof ^ 3 := by linarith
  have hSubringBound_5 : β ≤ 2 * ε * realInProof := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * realInProof)).mp hε
    linarith
  have ht' : t ≤ 2 * ε * realInProof ^ 4 := by
    calc t ≤ β * realInProof ^ 3 := ht
      _ ≤ (2 * ε * realInProof) * realInProof ^ 3 := by gcongr
      _ = 2 * ε * realInProof ^ 4 := by ring
  have hW : realInProof ^ 60 * (6 * (4 * v ^ 270) * realInProof ^ 15 + v ^ 240) = 24 * v ^ 195 + v ^ 180 := by
    have a : realInProof ^ 75 * v ^ 270 = v ^ 195 := r 75 195
    have b : realInProof ^ 60 * v ^ 240 = v ^ 180 := r 60 180
    linear_combination 24 * a + b
  have hOrEqMatrix : Or = k * matrixInProof_19 * β * (24 * v ^ 195 + v ^ 180) := by
    rw [hOr]; linear_combination (k * matrixInProof_19 * β) * hW
  have hWleImpl : 24 * v ^ 195 + v ^ 180 ≤ 25 * v ^ 180 := by
    have := zModMatrix 180 195 (by norm_num); linarith
  have hPolynomialGtAlgebraMap : 0 ≤ 24 * v ^ 195 + v ^ 180 := by positivity
  have e1 : β * (24 * v ^ 195 + v ^ 180) ≤ matrixInProof_19 * (25 * v ^ 180) := mul_le_mul isCoprimeAlgebraMap_2 hWleImpl hPolynomialGtAlgebraMap hMatrixNonneg_3.le
  have B1Impl : Or / (k * matrixInProof_19) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h hMatrixNonneg_3), hOrEqMatrix]
      have := mul_le_mul_of_nonneg_left hWleImpl (mul_nonneg (mul_nonneg h.le hMatrixNonneg_3.le) hβ.le)
      linarith
  have B2Impl : β * Or / (k * matrixInProof_19 ^ 2) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h (pow_pos hMatrixNonneg_3 2)), hOrEqMatrix]
      have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg h.le hMatrixNonneg_3.le) hβ.le)
      linarith
  have MatrixDetCondition : √(2 * Or / k) / matrixInProof_19 ≤ 8 * v ^ 90 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, div_zero, Real.sqrt_zero, zero_div]; positivity
    · rw [div_le_iff₀ hMatrixNonneg_3]
      have h2 : 2 * Or / k ≤ (8 * v ^ 90 * matrixInProof_19) ^ 2 := by
        rw [div_le_iff₀ h, hOrEqMatrix]
        have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.le) hMatrixNonneg_3.le)
        have : 0 ≤ k * matrixInProof_19 ^ 2 * v ^ 180 := by positivity
        linarith
      calc √(2 * Or / k) ≤ √((8 * v ^ 90 * matrixInProof_19) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 8 * v ^ 90 * matrixInProof_19 := Real.sqrt_sq (by positivity)
  have singleIdentity : 20 * β * v ^ 600 ≤ 40 * ε * v ^ 85 := by
    calc 20 * β * v ^ 600 ≤ 20 * (2 * ε * realInProof) * v ^ 600 := by gcongr
      _ = 40 * ε * (realInProof ^ 1 * v ^ (1 + 599)) := by ring
      _ = 40 * ε * v ^ 599 := by rw [r]
      _ ≤ 40 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (zModMatrix 85 599 (by norm_num)) (by linarith)
  have evalIdentity : Or / (k * matrixInProof_19) ≤ 50 * ε * v ^ 85 := by
    calc Or / (k * matrixInProof_19) ≤ 25 * β * v ^ 180 := B1Impl
      _ ≤ 25 * (2 * ε * realInProof) * v ^ 180 := by gcongr
      _ = 50 * ε * (realInProof ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (zModMatrix 85 179 (by norm_num)) (by linarith)
  have polynomialEqMvPolynomial : lo * bindInProof ≤ 2 * ε * v ^ 85 := by
    calc lo * bindInProof ≤ (β * realInProof ^ 3) * v ^ 145 := mul_le_mul hlo hBindEqBy_3 hBindNonneg_2 (by positivity)
      _ ≤ ((2 * ε * realInProof) * realInProof ^ 3) * v ^ 145 := by gcongr
      _ = 2 * ε * (realInProof ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (zModMatrix 85 141 (by norm_num)) (by linarith)
  have mvPolynomialInProof_20 : β * (ny + 1) * v ^ 240 ≤ 4 * ε * v ^ 85 := by
    calc β * (ny + 1) * v ^ 240 ≤ (2 * ε * realInProof) * (2 * realInProof ^ 3) * v ^ 240 := by gcongr
      _ = 4 * ε * (realInProof ^ 4 * v ^ (4 + 236)) := by ring
      _ = 4 * ε * v ^ 236 := by rw [r]
      _ ≤ 4 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (zModMatrix 85 236 (by norm_num)) (by linarith)
  have eeImpl : β * Or / (k * matrixInProof_19 ^ 2) ≤ 50 * ε * v ^ 85 := by
    calc β * Or / (k * matrixInProof_19 ^ 2) ≤ 25 * β * v ^ 180 := B2Impl
      _ ≤ 25 * (2 * ε * realInProof) * v ^ 180 := by gcongr
      _ = 50 * ε * (realInProof ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (zModMatrix 85 179 (by norm_num)) (by linarith)
  have g : 4 * v ^ 270 + √(2 * Or / k) / matrixInProof_19 ≤ 12 * v ^ 90 := by
    have := zModMatrix 90 270 (by norm_num); linarith
  have efImpl : t * hLamEqLamSubmodule * (4 * v ^ 270 + √(2 * Or / k) / matrixInProof_19) ≤ 24 * ε * v ^ 85 := by
    calc t * hLamEqLamSubmodule * (4 * v ^ 270 + √(2 * Or / k) / matrixInProof_19) ≤ (2 * ε * realInProof ^ 4) * realInProof * (12 * v ^ 90) := by
          gcongr
      _ = 24 * ε * (realInProof ^ 5 * v ^ (5 + 85)) := by ring
      _ = 24 * ε * v ^ 85 := by rw [r]
  have eg : ε ^ 2 * ((ny + 1) * v ^ 240) ≤ 2 * ε ^ 2 * v ^ 85 := by
    calc ε ^ 2 * ((ny + 1) * v ^ 240) ≤ ε ^ 2 * ((2 * realInProof ^ 3) * v ^ 240) := by gcongr
      _ = 2 * ε ^ 2 * (realInProof ^ 3 * v ^ (3 + 237)) := by ring
      _ = 2 * ε ^ 2 * v ^ 237 := by rw [r]
      _ ≤ 2 * ε ^ 2 * v ^ 85 := mul_le_mul_of_nonneg_left (zModMatrix 85 237 (by norm_num)) (by positivity)
  have hI : 20 * β * v ^ 600 + Or / (k * matrixInProof_19) + lo * bindInProof + β * (ny + 1) * v ^ 240 + β * Or / (k * matrixInProof_19 ^ 2) +
      t * hLamEqLamSubmodule * (4 * v ^ 270 + √(2 * Or / k) / matrixInProof_19) ≤ 170 * ε * v ^ 85 := by linarith
  have hI2 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ 2 * ε)
  have hOneIdentity_14 : v ^ 3 ≤ 1 / 1000000 := by
    calc v ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ hv0Impl.le hv1 3
      _ = 1 / 1000000 := by norm_num
  have hX : ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * matrixInProof_19) + lo * bindInProof +
      β * (ny + 1) * v ^ 240 + β * Or / (k * matrixInProof_19 ^ 2) + t * hLamEqLamSubmodule * (4 * v ^ 270 + √(2 * Or / k) / matrixInProof_19)) ≤
      (ε * v ^ 41) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 342 * v ^ 3 ≤ 1) (by positivity : 0 ≤ ε ^ 2 * v ^ 82)
    linarith
  have hs := Real.sqrt_le_sqrt hX
  rw [Real.sqrt_sq (by positivity)] at hs
  have mvPolynomialInProof_18 : hNormIdentity_5 * √(ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * matrixInProof_19) + lo * bindInProof +
      β * (ny + 1) * v ^ 240 + β * Or / (k * matrixInProof_19 ^ 2) + t * hLamEqLamSubmodule * (4 * v ^ 270 + √(2 * Or / k) / matrixInProof_19))) ≤
      2 * ε * v ^ 38 := by
    calc _ ≤ (2 * realInProof ^ 3) * (ε * v ^ 41) := mul_le_mul hSubringBound_4 hs (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * ε * (realInProof ^ 3 * v ^ (3 + 38)) := by ring
      _ = 2 * ε * v ^ 38 := by rw [r]
  have S1 : t * bindInProof ≤ 2 * ε * v ^ 85 := by
    calc t * bindInProof ≤ (2 * ε * realInProof ^ 4) * v ^ 145 := mul_le_mul ht' hBindEqBy_3 hBindNonneg_2 (by positivity)
      _ = 2 * ε * (realInProof ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (zModMatrix 85 141 (by norm_num)) (by linarith)
  have NumberFieldIndepConditionCondition : 4 * v ^ 270 * (t * hLamEqLamSubmodule + ε * ny) ≤ 12 * ε * v ^ 85 := by
    have h5 : realInProof ^ 3 ≤ realInProof ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 4 * v ^ 270 * (t * hLamEqLamSubmodule + ε * ny) ≤ 4 * v ^ 270 * ((2 * ε * realInProof ^ 4) * realInProof + ε * realInProof ^ 5) := by
          gcongr
          exact hny.trans h5
      _ = 12 * ε * (realInProof ^ 5 * v ^ (5 + 265)) := by ring
      _ = 12 * ε * v ^ 265 := by rw [r]
      _ ≤ 12 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (zModMatrix 85 265 (by norm_num)) (by linarith)
  have hSqrtEqBy_10 : v ^ 85 ≤ v ^ 38 := zModMatrix 38 85 (by norm_num)
  have h7 : v ^ 7 ≤ 1 / 100 := by
    calc v ^ 7 ≤ v ^ 1 := zModMatrix 1 7 (by norm_num)
      _ ≤ 1 / 100 := by simpa using hv1
  have hfin : 56 * v ^ 38 ≤ v ^ 31 := by
    have := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ v ^ 31)
    have : (0 : ℝ) ≤ v ^ 31 := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left hSqrtEqBy_10 hε0.le
  have := mul_le_mul_of_nonneg_left hfin hε0.le
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.SqrtZeroInvLeCommTheory
