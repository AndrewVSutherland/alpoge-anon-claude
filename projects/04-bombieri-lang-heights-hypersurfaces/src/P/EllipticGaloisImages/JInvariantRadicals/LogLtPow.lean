module
public import P.EllipticGaloisImages.JInvariantRadicals.LogLePow

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem logLtPow {d : ℕ} (hd : 1 ≤ d) {X : ℝ} (hX : 10 ^ 50 * d ≤ X) {p : ℕ}
    (hp : X ^ (640 * d) < p) : X ^ (65 * d) * log p ^ (8 * d + 3) < (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hX1 : 1 ≤ X := by
    have hLamEqZeroLe : (1 : ℝ) ≤ 10 ^ 50 := by norm_num
    nlinarith
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hUnderIdentity : 1 ≤ X ^ (640 * d) := one_le_pow₀ hX1
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) ≤ p := by linarith
  set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hq
  have hq0Impl : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have realInProof_66 : q ^ 8 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0]
    norm_num
  have hMvPolynomialIdentity_19 : X ^ (80 * d) < q := by
    refine lt_of_pow_lt_pow_left₀ 8 hq0Impl.le ?_
    rw [realInProof_66, ← pow_mul]
    have h : 80 * d * 8 = 640 * d := by ring
    rw [h]
    exact hp
  have differentiableOnEqExp := logLePow_32 hp1 (8 * d + 3)
  rw [← hq] at differentiableOnEqExp
  have hc : (8 * ((8 * d + 3 : ℕ) : ℝ)) ≤ X := by
    push_cast
    have hLamEqZeroLe : (88 : ℝ) ≤ 10 ^ 50 := by norm_num
    nlinarith
  have hc0 : (0 : ℝ) ≤ 8 * ((8 * d + 3 : ℕ) : ℝ) := by positivity
  have hcXImpl : (8 * ((8 * d + 3 : ℕ) : ℝ)) ^ (8 * d + 3) ≤ X ^ (11 * d) :=
    (pow_le_pow_left₀ hc0 hc _).trans (pow_le_pow_right₀ hX1 (by omega))
  have hFinrankIdentity_3 : log p ^ (8 * d + 3) ≤ X ^ (11 * d) * q :=
    differentiableOnEqExp.trans (mul_le_mul_of_nonneg_right hcXImpl hq0Impl.le)
  have expInProof_148 : X ^ (65 * d) * X ^ (11 * d) ≤ X ^ (80 * d) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hq4 : (p : ℝ) ^ (1 / 4 : ℝ) = q * q := by
    rw [hq, ← Real.rpow_add (by linarith)]
    norm_num
  rw [hq4]
  calc X ^ (65 * d) * log p ^ (8 * d + 3) ≤ X ^ (65 * d) * (X ^ (11 * d) * q) :=
        mul_le_mul_of_nonneg_left hFinrankIdentity_3 (pow_nonneg hClosedBallMembership _)
    _ = X ^ (65 * d) * X ^ (11 * d) * q := by ring
    _ ≤ X ^ (80 * d) * q := mul_le_mul_of_nonneg_right expInProof_148 hq0Impl.le
    _ < q * q := mul_lt_mul_of_pos_right hMvPolynomialIdentity_19 hq0Impl

end Corollaries
