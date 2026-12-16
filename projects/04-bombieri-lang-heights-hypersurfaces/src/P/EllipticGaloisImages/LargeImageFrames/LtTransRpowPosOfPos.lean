module
public import P.EllipticGaloisImages.LargeImageFrames.PowLtLog

@[expose] public section

namespace Corollaries.LargeModPImage

open Real

theorem ltTransRpowPosOfPos {p A d h : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A) (hp : A ^ 600 < p)
    (hh : 0 ≤ h) (hbound : h ≤ 10 ^ 6 * A * d ^ 3 * log p ^ 2)
    (himage : p ≤ 10 ^ 700 * (d + h) ^ 120) : False := by
  obtain ⟨hbig, hL1Impl, hLamIdentity_4, -⟩ := powLtLog hd hA hp
  have hp0 : 0 < p := lt_trans (by positivity) hbig
  set q : ℝ := p ^ (1 / 1200 : ℝ) with circleMapInProof_6
  have hq0Impl : 0 < q := rpow_pos_of_pos hp0 _
  have hqp : q ^ 1200 = p := by
    rw [circleMapInProof_6, ← rpow_natCast, ← rpow_mul hp0.le]
    norm_num
  have hPowEqBy_717 : (10 : ℝ) ^ 15 < q := by
    refine lt_of_pow_lt_pow_left₀ 1200 hq0Impl.le ?_
    rw [← pow_mul, hqp]
    exact hbig
  have hD3EqAdd : d ^ 3 ≤ d ^ 7 := pow_le_pow_right₀ hd (by norm_num)
  have hFinrankEqLeSelfPow : d ≤ d ^ 7 := le_self_pow₀ hd (by norm_num)
  have hPowEqBy_654 : d ^ 7 ≤ A := by
    have h1 : 1 ≤ d ^ 7 := one_le_pow₀ hd
    nlinarith
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hd) hPowEqBy_654
  have hALeAdd : A ^ 2 < q ^ 4 := by
    refine lt_of_pow_lt_pow_left₀ 300 (by positivity) ?_
    calc (A ^ 2) ^ 300 = A ^ 600 := by ring
      _ < p := hp
      _ = q ^ 1200 := hqp.symm
      _ = (q ^ 4) ^ 300 := by ring
  have hL0Impl : 0 ≤ log p := by linarith
  have hHahnSeriesIdentity : 1 ≤ log p ^ 2 := one_le_pow₀ hL1Impl
  have hDistBound_10 : d ≤ A ^ 2 * log p ^ 2 := by
    have hIntegrableGtMul_2 : A ≤ A ^ 2 := by nlinarith
    have hA2 : A ^ 2 ≤ A ^ 2 * log p ^ 2 := le_mul_of_one_le_right (by positivity) hHahnSeriesIdentity
    linarith
  have hLogEqBy_16 : h ≤ 10 ^ 6 * (A ^ 2 * log p ^ 2) := by
    calc h ≤ 10 ^ 6 * A * d ^ 3 * log p ^ 2 := hbound
      _ ≤ 10 ^ 6 * A * A * log p ^ 2 := by gcongr; linarith
      _ = 10 ^ 6 * (A ^ 2 * log p ^ 2) := by ring
  have hYDvdQ : A ^ 2 * log p ^ 2 ≤ 1440000 * q ^ 6 := by
    calc A ^ 2 * log p ^ 2 ≤ q ^ 4 * (1200 * q) ^ 2 :=
          mul_le_mul hALeAdd.le (pow_le_pow_left₀ hL0Impl hLamIdentity_4 2) (by positivity) (by positivity)
      _ = 1440000 * q ^ 6 := by ring
  have hX : d + h ≤ 10 ^ 13 * q ^ 6 := by
    have hPowIdentity_29 : 0 ≤ q ^ 6 := by positivity
    nlinarith
  have hLogBound_50 : q ^ 480 * q ^ 720 ≤ (10 ^ 700 * (10 ^ 13) ^ 120) * q ^ 720 := by
    calc q ^ 480 * q ^ 720 = p := by rw [← pow_add, hqp]
      _ ≤ 10 ^ 700 * (d + h) ^ 120 := himage
      _ ≤ 10 ^ 700 * (10 ^ 13 * q ^ 6) ^ 120 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hX 120) (by positivity)
      _ = (10 ^ 700 * (10 ^ 13) ^ 120) * q ^ 720 := by rw [mul_pow, ← pow_mul q, mul_assoc]
  have hPowIdentity_867 : q ^ 480 ≤ 10 ^ 700 * (10 ^ 13) ^ 120 :=
    le_of_mul_le_mul_right hLogBound_50 (by positivity)
  have hlowImpl : ((10 : ℝ) ^ 15) ^ 480 < q ^ 480 := pow_lt_pow_left₀ hPowEqBy_717 (by positivity) (by norm_num)
  have hcmp : (10 : ℝ) ^ 700 * (10 ^ 13) ^ 120 ≤ ((10 : ℝ) ^ 15) ^ 480 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact lt_irrefl _ ((hPowIdentity_867.trans hcmp).trans_lt hlowImpl)

end Corollaries.LargeModPImage
