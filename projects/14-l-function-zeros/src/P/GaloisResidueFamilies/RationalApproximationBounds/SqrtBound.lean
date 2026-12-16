module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants

@[expose] public section

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.PowLePowOfLeOneAddLeAddThreeTheory.DivInvEqMulPowLePowOfLeOneTheory

theorem powIdentity_149 {S : ℝ} (hS : 0 < S) (k : ℕ) : S ^ k * S⁻¹ ^ k = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ hS.ne', one_pow]

theorem logLeY_2 {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : Real.log x ≤ y :=
  (Real.log_le_sub_one_of_pos hx).trans (by linarith)

theorem valueEqZero_23 {S G c d n₁ n₂ e Λ S₁ B₁ S₂ e₂ B₂ : ℝ} (hS : 100 ≤ S) (hG : 100 ≤ G) (hn₁ : 1 ≤ n₁)
    (hn₂ : 1 ≤ n₂) (hn : n₁ * n₂ ≤ S) (hcSImpl : c ≤ S) (hd1Impl : 1 ≤ d) (hdc : d ≤ c) (he : 0 < e)
    (triMapIntCastEq : e ≤ S⁻¹ ^ 14) (hΛ : (G / e) ^ 20 ≤ Λ) (h₁ : S₁ = n₁ * (G + 2))
    (hB₁ : B₁ = n₁ * G + c * n₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4)) (h₂ : S₂ = n₂ * (2 * S₁ + 2))
    (he₂ : e₂ = 20 * n₁ * S⁻¹ ^ 4) (hB₂ : B₂ = n₂ * B₁ + c * n₂ * S₂ * Real.log (2 * S₂ / e₂)) :
    d * (8 * S₁ * n₁ ^ 3 * (n₁ * G + c * n₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4))) / (S⁻¹ ^ 3) ^ 3 ≤ Λ ∧
      d * (8 * S₂ * n₂ ^ 3 * (n₂ * B₁ + c * n₂ * S₂ * Real.log (2 * S₂ / e₂))) / (S⁻¹ ^ 3) ^ 3 ≤ Λ ∧
      0 ≤ B₁ ∧ 1 ≤ 2 * S₁ ∧ 0 < e₂ ∧ e₂ ≤ 1 ∧ 2 * S₂ ≤ G ^ 2 * S ^ 20 ∧ B₂ ≤ G ^ 2 * S ^ 20 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hG0Impl : 0 < G := by linarith
  have hu0 : 0 < S⁻¹ := inv_pos.mpr hS0
  have hu1 : S⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hpk := powIdentity_149 hS0
  have hAddValuation : 0 < n₁ := by linarith
  have hAddValuation_2 : 0 < n₂ := by linarith
  have hLeTransIdentity_158 : n₁ ≤ S := le_trans (le_mul_of_one_le_right hAddValuation.le hn₂) hn
  have hLeTransIdentity_129 : n₂ ≤ S := le_trans (le_mul_of_one_le_left hAddValuation_2.le hn₁) hn
  have hc0 : 0 < c := by linarith
  have hd0Impl : 0 < d := by linarith
  have hdSImpl : d ≤ S := hdc.trans hcSImpl
  have hMulNonnegIdentity : 0 < S₁ := by rw [h₁]; positivity
  have hPowEqOneLePow_9 : 1 ≤ S₁ := by
    rw [h₁]
    calc (1 : ℝ) ≤ 1 * (G + 2) := by linarith
      _ ≤ n₁ * (G + 2) := by gcongr
  have hSBound_8 : S₁ ≤ 2 * S * G := by
    have := mul_le_mul_of_nonneg_left hG hS0.le
    rw [h₁]
    calc n₁ * (G + 2) ≤ S * (G + 2) := by gcongr
      _ ≤ 2 * S * G := by linarith
  have mvPolynomialInProof_11 : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
  have hq₁ : 2 * S₁ / S⁻¹ ^ 4 = 2 * S₁ * S ^ 4 := by
    rw [div_eq_iff (by positivity), mul_assoc (2 * S₁), hpk 4, mul_one]
  have hValueNonneg_118 : 0 ≤ Real.log (2 * S₁ / S⁻¹ ^ 4) := Real.log_nonneg (by rw [hq₁]; exact one_le_mul_of_one_le_of_one_le (by linarith) mvPolynomialInProof_11)
  have hL₁ : Real.log (2 * S₁ / S⁻¹ ^ 4) ≤ 4 * S ^ 5 * G := by
    refine logLeY_2 (by positivity) ?_
    rw [hq₁]
    calc 2 * S₁ * S ^ 4 ≤ 2 * (2 * S * G) * S ^ 4 := by gcongr
      _ = 4 * S ^ 5 * G := by ring
  have hValueNonneg_78 : 0 ≤ B₁ := by
    rw [hB₁]; exact add_nonneg (by positivity) (mul_nonneg (by positivity) hValueNonneg_118)
  have hBasicOpenBound : B₁ ≤ 9 * S ^ 8 * G ^ 2 := by
    have t1 : c * n₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4) ≤ S * S * (2 * S * G) * (4 * S ^ 5 * G) := by
      gcongr <;> first | assumption | positivity | linarith
    have t2 : n₁ * G ≤ S ^ 8 * G ^ 2 := by
      have a : S ≤ S ^ 8 := le_self_pow₀ hS1 (by norm_num)
      have b : G ≤ G ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      calc n₁ * G ≤ S * G := by gcongr
        _ ≤ S ^ 8 * G ^ 2 := by gcongr
    have e : S * S * (2 * S * G) * (4 * S ^ 5 * G) = 8 * S ^ 8 * G ^ 2 := by ring
    rw [hB₁]; linarith
  have logSc : G * S ^ 14 ≤ G / e := by
    rw [le_div_iff₀ he]
    calc G * S ^ 14 * e ≤ G * S ^ 14 * S⁻¹ ^ 14 := by gcongr
      _ = G := by rw [mul_assoc, hpk 14, mul_one]
  have hPowEqOneLeMulOfOneLeOfOneLe_8 : 1 ≤ G * S ^ 14 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hS1)
  have hCardEqBy_44 : G ^ 3 * S ^ 42 ≤ Λ := by
    calc G ^ 3 * S ^ 42 = (G * S ^ 14) ^ 3 := by ring
      _ ≤ (G / e) ^ 3 := pow_le_pow_left₀ (by linarith) logSc 3
      _ ≤ (G / e) ^ 20 := pow_le_pow_right₀ (hPowEqOneLeMulOfOneLeOfOneLe_8.trans logSc) (by norm_num)
      _ ≤ Λ := hΛ
  have hinv : (S⁻¹ ^ 3) ^ 3 = (S ^ 9)⁻¹ := by ring
  have hdivImpl : ∀ X : ℝ, X / (S⁻¹ ^ 3) ^ 3 = X * S ^ 9 := fun X => by rw [hinv, div_inv_eq_mul]
  have hPowEqBy_773 : (3888 : ℝ) ≤ S ^ 19 := by
    calc (3888 : ℝ) ≤ 100 ^ 19 := by norm_num
      _ ≤ S ^ 19 := pow_le_pow_left₀ (by norm_num) hS 19
  have hbig : ∀ k : ℝ, 0 ≤ k → k ≤ 3888 → k * S ^ 23 * G ^ 3 ≤ Λ := fun k hk0Impl hk => by
    have h1 : k * S ^ 23 * G ^ 3 ≤ S ^ 19 * S ^ 23 * G ^ 3 := by gcongr; linarith
    have h2 : S ^ 19 * S ^ 23 * G ^ 3 = G ^ 3 * S ^ 42 := by ring
    linarith
  have hMulNonnegIdentity_11 : 0 < S₂ := by rw [h₂]; positivity
  have hOneLePowIdentity_2 : 1 ≤ S₂ := by
    rw [h₂]
    calc (1 : ℝ) ≤ 1 * (2 * S₁ + 2) := by linarith
      _ ≤ n₂ * (2 * S₁ + 2) := by gcongr
  have hMulEqBy_273 : S₂ ≤ 6 * S * G := by
    have a : 2 * S₁ + 2 ≤ 6 * n₁ * G := by
      have := mul_le_mul_of_nonneg_left hG hAddValuation.le
      have hPowIdentity_292 : S₁ ≤ 2 * n₁ * G := by rw [h₁]; linarith
      linarith
    calc S₂ = n₂ * (2 * S₁ + 2) := h₂
      _ ≤ n₂ * (6 * n₁ * G) := by gcongr
      _ = 6 * (n₁ * n₂) * G := by ring
      _ ≤ 6 * S * G := by gcongr
  have hPowIdentity_10 : S⁻¹ ^ 4 ≤ e₂ := by rw [he₂]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hMulPosIdentity : 0 < e₂ := (pow_pos hu0 4).trans_le hPowIdentity_10
  have hInvLeOneOfOneLeIdentity : e₂ ≤ 1 := by
    have a : S * S⁻¹ ^ 4 = S⁻¹ ^ 3 := by
      rw [show S * S⁻¹ ^ 4 = (S * S⁻¹) * S⁻¹ ^ 3 by ring, mul_inv_cancel₀ hS0.ne', one_mul]
    have b : S⁻¹ ^ 3 ≤ 1 / 1000000 := by
      calc S⁻¹ ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ hu0.le hu1 3
        _ = 1 / 1000000 := by norm_num
    have c' : n₁ * S⁻¹ ^ 4 ≤ S * S⁻¹ ^ 4 := by gcongr
    rw [he₂]; linarith
  have hq₂ : 2 * S₂ / e₂ ≤ 2 * S₂ * S ^ 4 := by
    rw [div_le_iff₀ hMulPosIdentity]
    calc 2 * S₂ = 2 * S₂ * S ^ 4 * S⁻¹ ^ 4 := by rw [mul_assoc (2 * S₂), hpk 4, mul_one]
      _ ≤ 2 * S₂ * S ^ 4 * e₂ := by gcongr
  have hOneLeIffNeZeroIdentity_7 : 1 ≤ 2 * S₂ / e₂ := by rw [le_div_iff₀ hMulPosIdentity]; linarith
  have hLogEqLogNonneg_86 : 0 ≤ Real.log (2 * S₂ / e₂) := Real.log_nonneg hOneLeIffNeZeroIdentity_7
  have hL₂ : Real.log (2 * S₂ / e₂) ≤ 12 * S ^ 5 * G := by
    refine logLeY_2 (by positivity) (hq₂.trans ?_)
    calc 2 * S₂ * S ^ 4 ≤ 2 * (6 * S * G) * S ^ 4 := by gcongr
      _ = 12 * S ^ 5 * G := by ring
  have hValueNonneg_86 : 0 ≤ B₂ := by
    rw [hB₂]; exact add_nonneg (by positivity) (mul_nonneg (by positivity) hLogEqLogNonneg_86)
  have hPowEqBy_387 : B₂ ≤ 81 * S ^ 9 * G ^ 2 := by
    have t1 : c * n₂ * S₂ * Real.log (2 * S₂ / e₂) ≤ S * S * (6 * S * G) * (12 * S ^ 5 * G) := by
      gcongr <;> first | assumption | positivity | linarith
    have t2 : n₂ * B₁ ≤ S * (9 * S ^ 8 * G ^ 2) := by gcongr
    have t3Impl : S ^ 8 * G ^ 2 ≤ S ^ 9 * G ^ 2 := by
      have : S ^ 8 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
      gcongr
    have e1 : S * S * (6 * S * G) * (12 * S ^ 5 * G) = 72 * S ^ 8 * G ^ 2 := by ring
    have e2 : S * (9 * S ^ 8 * G ^ 2) = 9 * S ^ 9 * G ^ 2 := by ring
    rw [hB₂]; linarith
  have hValueNonneg_28 : (81 : ℝ) * S ^ 9 ≤ S ^ 20 := by
    have : (81 : ℝ) ≤ S ^ 11 := by
      calc (81 : ℝ) ≤ 100 ^ 11 := by norm_num
        _ ≤ S ^ 11 := pow_le_pow_left₀ (by norm_num) hS 11
    calc (81 : ℝ) * S ^ 9 ≤ S ^ 11 * S ^ 9 := by gcongr
      _ = S ^ 20 := by ring
  refine ⟨?_, ?_, hValueNonneg_78, by linarith, hMulPosIdentity, hInvLeOneOfOneLeIdentity, ?_, ?_⟩
  · rw [← hB₁, hdivImpl]
    have p1 : 8 * S₁ * n₁ ^ 3 ≤ 8 * (2 * S * G) * S ^ 3 := by
      have h3 : n₁ ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by linarith) (by assumption) 3
      have := mul_le_mul (by assumption : S₁ ≤ 2 * S * G) h3 (by positivity) (by positivity)
      linarith
    have p2 : 8 * S₁ * n₁ ^ 3 * B₁ ≤ 8 * (2 * S * G) * S ^ 3 * (9 * S ^ 8 * G ^ 2) :=
      mul_le_mul p1 (by assumption) (by assumption) (by positivity)
    have : d * (8 * S₁ * n₁ ^ 3 * B₁) ≤ S * (8 * (2 * S * G) * S ^ 3 * (9 * S ^ 8 * G ^ 2)) :=
      mul_le_mul hdSImpl p2 (mul_nonneg (by positivity) (by assumption)) hS0.le
    have e : S * (8 * (2 * S * G) * S ^ 3 * (9 * S ^ 8 * G ^ 2)) * S ^ 9 = 144 * S ^ 22 * G ^ 3 := by ring
    have e' : (144 : ℝ) * S ^ 22 * G ^ 3 ≤ 144 * S ^ 23 * G ^ 3 := by
      have := pow_le_pow_right₀ hS1 (show 22 ≤ 23 by norm_num)
      gcongr
    have h9Impl : d * (8 * S₁ * n₁ ^ 3 * B₁) * S ^ 9 ≤ S * (8 * (2 * S * G) * S ^ 3 * (9 * S ^ 8 * G ^ 2)) * S ^ 9 := by
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have := hbig 144 (by norm_num) (by norm_num)
    linarith
  · rw [← hB₂, hdivImpl]
    have p1 : 8 * S₂ * n₂ ^ 3 ≤ 8 * (6 * S * G) * S ^ 3 := by
      have h3 : n₂ ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by linarith) (by assumption) 3
      have := mul_le_mul (by assumption : S₂ ≤ 6 * S * G) h3 (by positivity) (by positivity)
      linarith
    have p2 : 8 * S₂ * n₂ ^ 3 * B₂ ≤ 8 * (6 * S * G) * S ^ 3 * (81 * S ^ 9 * G ^ 2) :=
      mul_le_mul p1 (by assumption) (by assumption) (by positivity)
    have : d * (8 * S₂ * n₂ ^ 3 * B₂) ≤ S * (8 * (6 * S * G) * S ^ 3 * (81 * S ^ 9 * G ^ 2)) :=
      mul_le_mul hdSImpl p2 (mul_nonneg (by positivity) (by assumption)) hS0.le
    have e : S * (8 * (6 * S * G) * S ^ 3 * (81 * S ^ 9 * G ^ 2)) * S ^ 9 = 3888 * S ^ 23 * G ^ 3 := by ring
    have h9Impl : d * (8 * S₂ * n₂ ^ 3 * B₂) * S ^ 9 ≤ S * (8 * (6 * S * G) * S ^ 3 * (81 * S ^ 9 * G ^ 2)) * S ^ 9 := by
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have := hbig 3888 (by norm_num) le_rfl
    linarith
  · have : 12 * S * G ≤ G ^ 2 * S ^ 20 := by
      have a : 12 * S ≤ S ^ 20 := by
        have : S ≤ S ^ 19 := le_self_pow₀ hS1 (by norm_num)
        calc 12 * S ≤ S * S := by gcongr; linarith
          _ ≤ S ^ 19 * S := by gcongr
          _ = S ^ 20 := by ring
      have b : G ≤ G ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      calc 12 * S * G ≤ S ^ 20 * G ^ 2 := by gcongr
        _ = G ^ 2 * S ^ 20 := by ring
    linarith
  · calc B₂ ≤ 81 * S ^ 9 * G ^ 2 := hPowEqBy_387
      _ ≤ S ^ 20 * G ^ 2 := by gcongr
      _ = G ^ 2 * S ^ 20 := by ring

theorem sqrtBound_3 {S e n₁ n₂ m : ℝ} (hS : 100 ≤ S) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hm0 : 0 ≤ m) (hm : m ≤ n₂)
    (hn : n₁ * n₂ ≤ S) (he0 : 0 ≤ e) (he : e ≤ S⁻¹ ^ 14) :
    (20 * n₂ * (20 * n₁ * S⁻¹ ^ 4) + S⁻¹ ^ 3) + m * (20 * n₁ * S⁻¹ ^ 4 + S⁻¹ ^ 3) + m * (n₁ * e) ≤ S⁻¹ ∧
      m * n₁ * e + m * S⁻¹ ^ 3 + S⁻¹ ^ 3 ≤ S⁻¹ ∧ 20 * n₂ * (20 * n₁ * S⁻¹ ^ 4) ≤ S⁻¹ := by
  have hS0 : 0 < S := by linarith
  have hu0 : 0 < S⁻¹ := inv_pos.mpr hS0
  have hu1 : S⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have factInProof_2 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have hLeTransIdentity_129 : n₂ ≤ S := le_trans (le_mul_of_one_le_left (by linarith) hn₁) hn
  have a1 : n₁ * n₂ * S⁻¹ ^ 4 ≤ S⁻¹ ^ 3 := by
    calc n₁ * n₂ * S⁻¹ ^ 4 ≤ S * S⁻¹ ^ 4 := by gcongr
      _ = S⁻¹ ^ 3 := by rw [show S * S⁻¹ ^ 4 = (S * S⁻¹) * S⁻¹ ^ 3 by ring, factInProof_2, one_mul]
  have a2 : m * n₁ ≤ n₁ * n₂ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm (by linarith)
  have a3 : m * n₁ * S⁻¹ ^ 4 ≤ S⁻¹ ^ 3 := (mul_le_mul_of_nonneg_right a2 (by positivity)).trans a1
  have a4Impl : m * S⁻¹ ^ 3 ≤ S⁻¹ ^ 2 := by
    calc m * S⁻¹ ^ 3 ≤ S * S⁻¹ ^ 3 := by gcongr; linarith
      _ = S⁻¹ ^ 2 := by rw [show S * S⁻¹ ^ 3 = (S * S⁻¹) * S⁻¹ ^ 2 by ring, factInProof_2, one_mul]
  have ackBound_2 : m * n₁ * e ≤ S⁻¹ ^ 3 := by
    have b1Impl : m * n₁ * e ≤ m * n₁ * S⁻¹ ^ 14 := mul_le_mul_of_nonneg_left he (by positivity)
    have b2Impl : S⁻¹ ^ 14 ≤ S⁻¹ ^ 4 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have b3Impl : m * n₁ * S⁻¹ ^ 14 ≤ m * n₁ * S⁻¹ ^ 4 := mul_le_mul_of_nonneg_left b2Impl (by positivity)
    linarith
  have primrecGtUnpair : S⁻¹ ^ 2 ≤ S⁻¹ / 100 := by
    have h2 : S⁻¹ ^ 2 = S⁻¹ * S⁻¹ := by ring
    have := mul_le_mul_of_nonneg_left hu1 hu0.le
    rw [h2]; linarith
  have wittVector : S⁻¹ ^ 3 ≤ S⁻¹ / 10000 := by
    have h3 : S⁻¹ ^ 3 = S⁻¹ ^ 2 * S⁻¹ := by ring
    have := mul_le_mul_of_nonneg_right primrecGtUnpair hu0.le
    rw [h3]; linarith
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end ArtinLSeries.GaloisConjugateShifts.PowLePowOfLeOneAddLeAddThreeTheory.DivInvEqMulPowLePowOfLeOneTheory
