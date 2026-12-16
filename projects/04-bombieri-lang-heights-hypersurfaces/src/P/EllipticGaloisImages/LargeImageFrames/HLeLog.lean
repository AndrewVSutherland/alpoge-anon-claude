module
public import P.EllipticGaloisImages.LargeImageFrames.PowLtLog

@[expose] public section

namespace Corollaries.LargeModPImage

open Real

theorem hLeLog {p A d h P R D : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A)
    (hp : A ^ 600 < p) (hh : 0 ≤ h) (carrierInProof_15 : h + 1 ≤ 3600 * (1 + A * (1 + D)) * log p)
    (hdisc : D ≤ d * R + d ^ 2 * log d)
    (isDedekindDomainHeightOneSpectrum_8 : R ≤ log (6 * p) + d * P + 2 * d ^ 2 * log p +
      10 ^ 33 * d ^ 6 * (h + log p ^ 3) / p ^ (1 / 4 : ℝ))
    (valuationWithZero_4 : P ≤ 2 / (p + 1) * h + 80) : h ≤ 10 ^ 6 * A * d ^ 3 * log p ^ 2 := by
  obtain ⟨hLogLeSubOneOfPos_2, hL1Impl, -, hq⟩ := powLtLog hd hA hp
  have hp1 : 1 ≤ p := le_of_lt (lt_of_le_of_lt (one_le_pow₀ (by norm_num)) hLogLeSubOneOfPos_2)
  clear hLogLeSubOneOfPos_2 hp
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp1
  have hd0Impl : 0 ≤ d := by linarith
  have hFinrankEqLeSelfPow : 1 ≤ d ^ 7 := one_le_pow₀ hd
  have hA1 : 1 ≤ A := by nlinarith
  have hA0Impl : 0 ≤ A := by linarith
  have hq0Impl : 0 < p ^ (1 / 4 : ℝ) := rpow_pos_of_pos hp0 _
  have hqp : p ^ (1 / 4 : ℝ) ≤ p + 1 := by
    have := rpow_le_rpow_of_exponent_le hp1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rw [rpow_one] at this
    linarith
  have hOneBound_36 : log (6 * p) ≤ 5 + log p := by
    rw [log_mul (by norm_num) hp0.ne']
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have hLdNonneg : log d ≤ d := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  generalize log p = L at *
  generalize p ^ (1 / 4 : ℝ) = q at *
  have hL0Impl : 0 ≤ L := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = h / q := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = L ^ 3 / q := ⟨_, rfl⟩
  have hClosedBallMembership : 0 ≤ X := hX ▸ div_nonneg hh hq0Impl.le
  have hK0 : 10 ^ 70 * (A * d ^ 7 * L ^ 4) ≤ q := by
    have := mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ A * L ^ 4)
    nlinarith
  have hK1 : 10 ^ 70 * (A * L * d ^ 7) ≤ q := by
    have frameInProof_5 : L ≤ L ^ 4 := le_self_pow₀ hL1Impl (by norm_num)
    have := mul_le_mul_of_nonneg_left frameInProof_5 (by positivity : (0 : ℝ) ≤ 10 ^ 70 * (A * d ^ 7))
    nlinarith
  have extInProof_17 : 10 ^ 70 * (A * L * d ^ 7 * X) ≤ h := by
    rw [hX, show 10 ^ 70 * (A * L * d ^ 7 * (h / q)) = 10 ^ 70 * (A * L * d ^ 7) * h / q by ring,
      div_le_iff₀ hq0Impl]
    nlinarith [mul_le_mul_of_nonneg_right hK1 hh]
  have hMLeY : 10 ^ 70 * (A * L * d ^ 7 * Y) ≤ 1 := by
    rw [hY, show 10 ^ 70 * (A * L * d ^ 7 * (L ^ 3 / q)) = 10 ^ 70 * (A * d ^ 7 * L ^ 4) / q by ring,
      div_le_one hq0Impl]
    exact hK0
  have hpx : 2 / (p + 1) * h ≤ 2 * X := by
    have h2 : 2 / (p + 1) ≤ 2 / q := div_le_div_of_nonneg_left (by norm_num) hq0Impl hqp
    have := mul_le_mul_of_nonneg_right h2 hh
    rw [hX]
    linarith [show 2 / q * h = 2 * (h / q) by ring]
  have hE : 10 ^ 33 * d ^ 6 * (h + L ^ 3) / q = 10 ^ 33 * d ^ 6 * X + 10 ^ 33 * d ^ 6 * Y := by
    rw [hX, hY]; ring
  rw [hE] at isDedekindDomainHeightOneSpectrum_8
  have hRb : R ≤ (5 + L) + d * (2 * X + 80) + 2 * d ^ 2 * L + 10 ^ 33 * d ^ 6 * X +
      10 ^ 33 * d ^ 6 * Y := by
    have := mul_le_mul_of_nonneg_left (valuationWithZero_4.trans (by linarith : 2 / (p + 1) * h + 80 ≤ 2 * X + 80)) hd0Impl
    linarith
  have hDb : D ≤ 89 * (d ^ 3 * L) + (2 + 10 ^ 33) * (d ^ 7 * X) + 10 ^ 33 * (d ^ 7 * Y) := by
    have hdR := mul_le_mul_of_nonneg_left hRb hd0Impl
    have hdl := mul_le_mul_of_nonneg_left hLdNonneg (by positivity : (0 : ℝ) ≤ d ^ 2)
    have h1 : d ≤ d ^ 3 := le_self_pow₀ hd (by norm_num)
    have h2 : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd (by norm_num)
    have h3 : d ^ 3 ≤ d ^ 3 * L := le_mul_of_one_le_right (by positivity) hL1Impl
    have h4 : d * L ≤ d ^ 3 * L := mul_le_mul_of_nonneg_right h1 hL0Impl
    have h5 : d ^ 2 * X ≤ d ^ 7 * X := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by norm_num)) hClosedBallMembership
    nlinarith
  have hI : 1 + A * (1 + D) ≤ 1 + A * (1 + (89 * (d ^ 3 * L) + (2 + 10 ^ 33) * (d ^ 7 * X) +
      10 ^ 33 * (d ^ 7 * Y))) := by
    have := mul_le_mul_of_nonneg_left hDb hA0Impl
    linarith
  have hJImpl := mul_le_mul_of_nonneg_right hI hL0Impl
  have g1 : 1 ≤ d ^ 3 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hL1Impl
  have g2 : A * L ≤ A * L * (d ^ 3 * L) := le_mul_of_one_le_right (by positivity) g1
  have continuousLinearMapInProof : L ≤ A * L := le_mul_of_one_le_left hL0Impl hA1
  have subgroupInProof_2 : 0 ≤ A * d ^ 3 * L ^ 2 := by positivity
  nlinarith

end Corollaries.LargeModPImage
