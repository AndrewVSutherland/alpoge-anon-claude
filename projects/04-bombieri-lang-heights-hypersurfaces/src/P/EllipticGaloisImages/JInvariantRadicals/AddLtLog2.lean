module
public import P.EllipticGaloisImages.JInvariantRadicals.NumberFieldWeierstrassCurveCondition
public import P.EllipticGaloisImages.JInvariantRadicals.LogLePow

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem addLtLog_2 {c γ d : ℕ} (hd : 1 ≤ d) {κ a : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5)
    (ha : 0 ≤ a) {p : ℕ} (hp : corollariesInProof_88 c γ d κ a < p) :
    144 * 480 * d + 1 < p ∧ 1000 ≤ p ∧ ⌈8 / (1 - 5 * κ / 6)⌉₊ ^ 2 ≤ p ∧
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
  unfold corollariesInProof_88 at hp
  set η : ℝ := 1 - 5 * κ / 6 with habInProof
  have hValueNonneg_21 : 0 < η := by rw [habInProof]; linarith
  have hOneBound_22 : η ≤ 1 / 6 := by rw [habInProof]; linarith
  have hinv : 6 ≤ 1 / η := by rw [le_div_iff₀ hValueNonneg_21]; linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcR : (1 : ℝ) ≤ (c : ℝ) + 1 := by have := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith
  have emptyInProof_10 : (1 : ℝ) ≤ (γ : ℝ) + 1 := by have := (Nat.cast_nonneg γ : (0 : ℝ) ≤ γ); linarith
  set W : ℝ := (d : ℝ) * ((γ : ℝ) + 1) * (1 + a) / η with spaceInProof_39
  set Y : ℝ := (1 + a) / η with hKAlgebraMap
  have hDivLeDivOfNonnegRightIdentity : 1 / η ≤ Y := div_le_div_of_nonneg_right (by linarith) hValueNonneg_21.le
  have hHahnSeriesIdentity : 1 ≤ Y := by linarith
  have hWeq : W = (d : ℝ) * ((γ : ℝ) + 1) * Y := by rw [spaceInProof_39, hKAlgebraMap]; ring
  have hDLeCard : (d : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := le_mul_of_one_le_right (by linarith) emptyInProof_10
  have hAddIdentity_129 : (1 : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := hdR.trans hDLeCard
  have hWEqPolynomial : (d : ℝ) ≤ W := by
    rw [hWeq]
    exact hDLeCard.trans (le_mul_of_one_le_right (by linarith) hHahnSeriesIdentity)
  have hWY : Y ≤ W := by
    rw [hWeq]
    exact le_mul_of_one_le_left (by linarith) hAddIdentity_129
  have hW1Impl : (1 : ℝ) ≤ W := hdR.trans hWEqPolynomial
  have hMulIdentity_14 : W ≤ W ^ 2 := le_self_pow₀ hW1Impl (by norm_num)
  set X : ℝ := 10 ^ 50 * ((c : ℝ) + 1) * W ^ 2 with logInProof_180
  have hDerivativeIdentity_3 : 10 ^ 50 * (d : ℝ) ≤ X := by
    calc 10 ^ 50 * (d : ℝ) = 10 ^ 50 * 1 * (d : ℝ) := by ring
      _ ≤ X := by rw [logInProof_180]; gcongr; exact hWEqPolynomial.trans hMulIdentity_14
  have hPowEqRpowNonneg : 10 ^ 50 * (1 / η) ^ 2 ≤ X := by
    calc 10 ^ 50 * (1 / η) ^ 2 = 10 ^ 50 * 1 * (1 / η) ^ 2 := by ring
      _ ≤ X := by rw [logInProof_180]; gcongr; exact hDivLeDivOfNonnegRightIdentity.trans hWY
  clear_value X W Y
  have hX1 : 1 ≤ X := by linarith
  have hUnderIdentity : X < p := lt_of_le_of_lt (le_self_pow₀ hX1 (by omega : 8 * (γ + 1) ≠ 0)) hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ((144 * 480 * d + 1 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h
  · have h : ((1000 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h.le
  · have hM : (⌈8 / η⌉₊ : ℝ) < 8 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have hPowIdentity_25 : 8 / η + 1 ≤ 9 * (1 / η) := by
      have : 8 / η = 8 * (1 / η) := by ring
      rw [this]; linarith
    have hM2 : ((⌈8 / η⌉₊ ^ 2 : ℕ) : ℝ) < p := by
      push_cast
      calc (⌈8 / η⌉₊ : ℝ) ^ 2 ≤ (9 * (1 / η)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hM.le.trans hPowIdentity_25) 2
        _ = 81 * (1 / η) ^ 2 := by ring
        _ ≤ 10 ^ 50 * (1 / η) ^ 2 := by gcongr; norm_num
        _ ≤ X := hPowEqRpowNonneg
        _ < p := hUnderIdentity
    exact_mod_cast hM2.le
  · set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with circleMapInProof_6
    have h8Impl : X ^ (8 : ℝ) ≤ p := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
      exact le_trans (pow_le_pow_right₀ hX1 (by omega : 8 ≤ 8 * (γ + 1))) hp.le
    have hq : X ≤ q := by
      calc X = (X ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← rpow_mul (by linarith)]; norm_num
        _ ≤ q := rpow_le_rpow (by positivity) h8Impl (by norm_num)
    have hq1Impl : 1 ≤ q := hX1.trans hq
    have hq2Impl : (p : ℝ) ^ (1 / 4 : ℝ) = q ^ 2 := by
      rw [circleMapInProof_6, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have toIntegerInProof : ((p : ℝ) ^ (1 / 24 : ℝ)) ^ 3 = q := by
      rw [circleMapInProof_6, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have differentiableOnEqExp : log p ≤ (p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24) :=
      log_le_rpow_div (by positivity) (by norm_num)
    have hLogIdentity_5 : log p ^ 3 ≤ 24 ^ 3 * q := by
      calc log p ^ 3 ≤ ((p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24)) ^ 3 :=
            pow_le_pow_left₀ (log_nonneg hp1) differentiableOnEqExp 3
        _ = 24 ^ 3 * q := by rw [div_pow, toIntegerInProof]; ring
    have hMulEqLtOfLtOfLe_2 : 10 ^ 50 ≤ η * q := by
      calc (10 : ℝ) ^ 50 ≤ 10 ^ 50 * (1 / η) := by linarith
        _ = η * (10 ^ 50 * (1 / η) ^ 2) := by field_simp
        _ ≤ η * X := mul_le_mul_of_nonneg_left hPowEqRpowNonneg hValueNonneg_21.le
        _ ≤ η * q := mul_le_mul_of_nonneg_left hq hValueNonneg_21.le
    rw [hq2Impl]
    calc 10 ^ 40 * (log p ^ 3 + 1) ≤ 10 ^ 40 * (24 ^ 3 * q + q) := by linarith
      _ ≤ 10 ^ 50 * q := by linarith
      _ ≤ η * q * q := mul_le_mul_of_nonneg_right hMulEqLtOfLtOfLe_2 (by linarith)
      _ = η * q ^ 2 := by ring

end Corollaries
