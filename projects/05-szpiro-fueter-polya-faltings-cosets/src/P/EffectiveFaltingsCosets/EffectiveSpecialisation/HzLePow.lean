module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LeSelfPowPowPos

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.AevalMvPowerSeriesTheory

private lemma powLeAdd_20 {m R d x z t : ℝ} (hm : 1 ≤ m) (hR : 0 ≤ R)
    (hd : 0 ≤ d) (hx : 0 ≤ x + 2 * d) (hz : z ≤ m * (R + 1) * (x + 2 * d))
    (ht : t ≤ 2 * (m + 1) * d) :
    1 / (8 * (m + 1) ^ 3 * (R + 1) + 1) * (5 * m * z + t + m ^ 2 * d) ≤ (x + 2 * d) / 8 + d := by
  have hpos : 0 < 8 * (m + 1) ^ 3 * (R + 1) + 1 := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hpos]
  have h5 : 5 * m * z ≤ 5 * m * (m * (R + 1) * (x + 2 * d)) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  have h6Impl : 5 * m ^ 2 ≤ (m + 1) ^ 3 := by nlinarith [sq_nonneg (m - 1)]
  have h7 : 0 ≤ (x + 2 * d) * (R + 1) * ((m + 1) ^ 3 - 5 * m ^ 2) :=
    mul_nonneg (mul_nonneg hx (by linarith)) (by linarith)
  have h8Impl : 2 * (m + 1) + m ^ 2 ≤ 8 * (m + 1) ^ 3 * (R + 1) := by
    have : 2 * (m + 1) + m ^ 2 ≤ 8 * (m + 1) ^ 3 := by nlinarith
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (m + 1) ^ 3) hR]
  have h9Impl := mul_le_mul_of_nonneg_right h8Impl hd
  have h10Impl : 0 ≤ (x + 2 * d) / 8 := by positivity
  nlinarith

private lemma powBoundInProof_827 {m R C d D : ℝ} (hm : 1 ≤ m) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hD : 1 ≤ D) :
    m * (R + 1) * (2 * C * D + 10 * (m + 1) ^ 3 * d) ≤
      4 * (m + 1) ^ 3 * (R + 1) * (C + (R + m + 2) ^ 2 * (d + 1)) * D := by
  have hMBound : 2 * m ≤ 4 * (m + 1) ^ 3 := by nlinarith [sq_nonneg (m + 1)]
  have hsq : 10 * m ≤ 4 * (R + m + 2) ^ 2 := by nlinarith
  have hAddIdentity_155 : 0 ≤ (R + 1) * C * D := by positivity
  have e1 : 2 * m * ((R + 1) * C * D) ≤ 4 * (m + 1) ^ 3 * ((R + 1) * C * D) :=
    mul_le_mul_of_nonneg_right hMBound hAddIdentity_155
  have hMultiplicityEqBy : 0 ≤ (m + 1) ^ 3 * (R + 1) := by positivity
  have hDBound : d ≤ (d + 1) * D := by nlinarith
  have e2 : 10 * m * d ≤ 4 * (R + m + 2) ^ 2 * ((d + 1) * D) := by
    have := mul_le_mul hsq hDBound hd (by positivity)
    linarith
  have e3Impl := mul_le_mul_of_nonneg_left e2 hMultiplicityEqBy
  nlinarith

theorem hzLePow {m R C d : ℕ} (hm : 1 ≤ m) {hf Z₁ hθ hz D B : ℝ} (hD : 1 ≤ D) (hhf : 0 ≤ hf)
    (hB : 0 ≤ B) (h1 : hz ≤ Z₁) (h2 : Z₁ ≤ m * (R + 1) * (hf + 2 * d)) (h3 : hθ ≤ 2 * (m + 1) * d)
    (h4 : hf ≤ 1 / (((8 * (m + 1) ^ 3 * (R + 1) : ℕ) : ℝ) + 1) * (5 * m * Z₁ + hθ + m ^ 2 * d) +
      C * D + 2 * (m + 1) ^ 2 * (d + hθ) + B) :
    hz ≤ ((4 * (m + 1) ^ 3 * (R + 1) : ℕ) : ℝ) * B +
      ((4 * (m + 1) ^ 3 * (R + 1) * (C + (R + m + 2) ^ 2 * (d + 1)) : ℕ) : ℝ) * D := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hcast : (((8 * (m + 1) ^ 3 * (R + 1) : ℕ) : ℝ) + 1) =
      8 * ((m : ℝ) + 1) ^ 3 * ((R : ℝ) + 1) + 1 := by
    push_cast; ring
  rw [hcast] at h4
  have hx : 0 ≤ hf + 2 * d := by positivity
  have hValuationIdentity := powLeAdd_20 hm₁ hR hd hx h2 h3
  have hPowEqBy_224 :
      2 * ((m : ℝ) + 1) ^ 2 * (d + hθ) ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d + 2 * (m + 1) * d) := by
    gcongr
  have hf_le : hf + 2 * d ≤ 2 * C * D + 10 * ((m : ℝ) + 1) ^ 3 * d + 2 * B := by
    have hCD : 0 ≤ (C : ℝ) * D := by positivity
    have e1 : 2 * ((m : ℝ) + 1) ^ 2 * (d + 2 * (m + 1) * d) ≤ 5 * ((m : ℝ) + 1) ^ 3 * d := by
      have : 2 * ((m : ℝ) + 1) ^ 2 * (1 + 2 * (m + 1)) ≤ 5 * ((m : ℝ) + 1) ^ 3 := by
        nlinarith [sq_nonneg ((m : ℝ) + 1)]
      nlinarith [mul_le_mul_of_nonneg_right this hd]
    have e2 : (4 : ℝ) * d ≤ ((m : ℝ) + 1) ^ 3 * d := by
      have : (4 : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hd
    have hP : 0 ≤ ((m : ℝ) + 1) ^ 3 * d := by positivity
    linear_combination (8 / 7 : ℝ) * h4 + (8 / 7 : ℝ) * hValuationIdentity + (8 / 7 : ℝ) * hPowEqBy_224 + (8 / 7 : ℝ) * e1 +
      (6 / 7 : ℝ) * e2 + (6 / 7 : ℝ) * hCD + (6 / 7 : ℝ) * hB + (24 / 7 : ℝ) * hP
  have aevalIdentityBound_3 : hz ≤ m * (R + 1) * (2 * C * D + 10 * ((m : ℝ) + 1) ^ 3 * d) +
      2 * m * (R + 1) * B := by
    have : (m : ℝ) * (R + 1) * (hf + 2 * d) ≤
        m * (R + 1) * (2 * C * D + 10 * ((m : ℝ) + 1) ^ 3 * d + 2 * B) :=
      mul_le_mul_of_nonneg_left hf_le (by positivity)
    linarith
  have hmainImpl := powBoundInProof_827 hm₁ hR hC hd hD
  have hMBound : 2 * (m : ℝ) ≤ 4 * ((m : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg ((m : ℝ) + 1)]
  have hAlgebraMapMemO : 0 ≤ ((R : ℝ) + 1) * B := by positivity
  have hBle := mul_le_mul_of_nonneg_right hMBound hAlgebraMapMemO
  push_cast
  linear_combination aevalIdentityBound_3 + hmainImpl + hBle

end Corollaries.LogCotangent.AevalMvPowerSeriesTheory
