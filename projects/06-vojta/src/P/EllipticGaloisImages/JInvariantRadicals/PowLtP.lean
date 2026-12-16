module
public import P.EllipticGaloisImages.JInvariantRadicals.NumberFieldWeierstrassCurveCondition
public import P.EllipticGaloisImages.JInvariantRadicals.LogLePow

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem powLtP {c γ d : ℕ} (hd : 1 ≤ d) {κ a t : ℝ} (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (ha : 0 ≤ a) (ht : 0 ≤ t) {p : ℕ} (hp : corollariesInProof_88 c γ d κ a < p)
    (hH : t + 1 ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6)) : (c : ℝ) * (d + t) ^ γ < p := by
  unfold corollariesInProof_88 at hp
  have hValueNonneg_21 : 0 < 1 - 5 * κ / 6 := by linarith
  set η : ℝ := 1 - 5 * κ / 6 with hη
  set Y : ℝ := (1 + a) / η with hY
  have hHahnSeriesIdentity : 1 ≤ Y := by
    rw [hY, le_div_iff₀ hValueNonneg_21]
    linarith
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hValueNonneg_24 : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set B : ℝ := d * (γ + 1) * (1 + a) / η with hB
  have matrixInProof_88 : B = d * (γ + 1) * Y := by rw [hB, hY]; ring
  have hB1 : 1 ≤ B := by
    rw [matrixInProof_88]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hd1Impl (by linarith)) hHahnSeriesIdentity
  set Z : ℝ := 10 ^ 50 * (c + 1) * B ^ 2 with hZImpl
  have hp' : Z ^ (8 * (γ + 1)) < p := hp
  clear_value η Y B Z
  have htargetInProof : B ≤ (c + 1) * B ^ 2 := by
    nlinarith [mul_nonneg hc0 (sq_nonneg B), mul_nonneg (by linarith : (0 : ℝ) ≤ B)
      (by linarith : (0 : ℝ) ≤ B - 1)]
  have disjointSupport : 10 ^ 50 * B ≤ Z := by
    rw [hZImpl, mul_assoc]
    exact mul_le_mul_of_nonneg_left htargetInProof (by norm_num)
  have hZ1 : 1 ≤ Z := by nlinarith
  have submoduleMatrix_215 : (c : ℝ) ≤ Z := by
    have h1 : 1 ≤ 10 ^ 50 * B ^ 2 := by nlinarith
    calc (c : ℝ) ≤ (c + 1) * 1 := by linarith
      _ ≤ (c + 1) * (10 ^ 50 * B ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Z := by rw [hZImpl]; ring
  have hZp : Z ≤ Z ^ (8 * (γ + 1)) := le_self_pow₀ hZ1 (by omega)
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hL : 1 ≤ log p := by
    rw [Real.le_log_iff_exp_le hp0]
    have h3 : (3 : ℝ) ≤ 10 ^ 50 * B := by nlinarith
    linarith [Real.exp_one_lt_d9]
  set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hq
  have hq1Impl : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have hq0Impl : 0 < q := by linarith
  have realInProof_66 : q ^ 8 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  clear_value q
  have hAevalIdentity_10 : Z ^ (γ + 1) < q := by
    refine lt_of_pow_lt_pow_left₀ 8 hq0Impl.le ?_
    rw [realInProof_66, ← pow_mul, mul_comm]
    exact hp'
  have differentiableOnEqExp := logLePow_32 hp1 γ
  rw [← hq] at differentiableOnEqExp
  set L : ℝ := log p with hLdef
  clear_value L
  have ht' : t ≤ 200 * Y * L := by
    have h : 200 * (1 + a) * L / η = 200 * Y * L := by rw [hY]; ring
    linarith
  have hAevalIdentity_19 : 1 ≤ Y * L := one_le_mul_of_one_le_of_one_le hHahnSeriesIdentity hL
  have hdt : (d : ℝ) + t ≤ 201 * d * Y * L := by
    have h1 : (d : ℝ) ≤ d * (Y * L) := le_mul_of_one_le_right (by linarith) hAevalIdentity_19
    have h2 : Y * L ≤ d * (Y * L) := le_mul_of_one_le_left (by linarith) hd1Impl
    nlinarith
  have hM0Impl : 0 ≤ 201 * d * Y := by positivity
  have hpowImpl : ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hdt γ
  have hMLeZ : 201 * d * Y * (8 * γ) ≤ Z := by
    have h : 201 * d * Y * (8 * γ) ≤ 1608 * B := by
      rw [matrixInProof_88]
      have hDistBound_10 : 0 ≤ (d : ℝ) * Y := by positivity
      nlinarith
    have h' : 1608 * B ≤ 10 ^ 50 * B := by nlinarith
    linarith
  have hPowEqBy_558 : (201 * d * Y) ^ γ * (8 * γ) ^ γ ≤ Z ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hMLeZ γ
  have hdt' : ((d : ℝ) + t) ^ γ ≤ Z ^ γ * q := by
    calc ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := hpowImpl
      _ ≤ (201 * d * Y) ^ γ * ((8 * γ) ^ γ * q) :=
          mul_le_mul_of_nonneg_left differentiableOnEqExp (pow_nonneg hM0Impl _)
      _ = (201 * d * Y) ^ γ * (8 * γ) ^ γ * q := by ring
      _ ≤ Z ^ γ * q := mul_le_mul_of_nonneg_right hPowEqBy_558 hq0Impl.le
  have hqqImpl : q * q ≤ (p : ℝ) := by
    rw [← realInProof_66, ← pow_two]
    exact pow_le_pow_right₀ hq1Impl (by norm_num)
  calc (c : ℝ) * (d + t) ^ γ ≤ c * (Z ^ γ * q) := mul_le_mul_of_nonneg_left hdt' hc0
    _ ≤ Z * (Z ^ γ * q) := mul_le_mul_of_nonneg_right submoduleMatrix_215 (by positivity)
    _ = Z ^ (γ + 1) * q := by ring
    _ < q * q := mul_lt_mul_of_pos_right hAevalIdentity_10 hq0Impl
    _ ≤ p := hqqImpl

end Corollaries
