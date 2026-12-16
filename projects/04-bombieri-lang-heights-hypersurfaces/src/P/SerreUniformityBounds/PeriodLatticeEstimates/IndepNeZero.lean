module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.EvalIffLogCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairLatticeTheory

namespace PeriodPairNatAbsCondition

open Complex

private lemma powBoundInProof_961 (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
  have h0 : 0 < a ^ 2 - |a * b| + b ^ 2 := by
    rw [abs_mul]
    rcases h with h | h
    · have := abs_pos.mpr h
      nlinarith [abs_nonneg b, sq_abs a, sq_abs b]
    · have := abs_pos.mpr h
      nlinarith [abs_nonneg a, sq_abs a, sq_abs b]
  omega

theorem indepNeZero : PeriodPairNatAbsCondition := by
  intro Λ l M measureInProof_22 ν₁ hred hl hτ h0 h1 hν
  obtain ⟨hle, hreImpl⟩ := hred
  set τ := Λ.ω₂ / Λ.ω₁ with matrixInProof_982
  have hω : Λ.ω₁ ≠ 0 := by
    intro h
    have := Λ.indep.ne_zero 0
    simp [h] at this
  have hτ1 : 1 ≤ ‖τ‖ := by
    rw [matrixInProof_982, norm_div, le_div_iff₀ (norm_pos_iff.mpr hω)]
    simpa using hle
  set x := τ.re
  set y := τ.im
  have hnorm : ‖τ‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hx : |x| ≤ 1 / 2 := hreImpl
  have hy2 : 3 / 4 ≤ y ^ 2 := by
    have : x ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
    nlinarith
  have uniformPoints_2 : |y| ≤ l := le_trans (Complex.abs_im_le_norm τ) hτ
  have hvImpl : ‖(measureInProof_22 : ℂ) + ν₁ * τ‖ ^ 2 = (measureInProof_22 + ν₁ * x) ^ 2 + (ν₁ * y) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, intCast_re, mul_re, intCast_im, zero_mul, sub_zero, add_im, mul_im,
      zero_add]
    ring
  have hform := powBoundInProof_961 measureInProof_22 ν₁ hν
  have hCoeffIdentity_5 : (1 : ℝ) ≤ (measureInProof_22 : ℝ) ^ 2 - |(measureInProof_22 : ℝ) * ν₁| + (ν₁ : ℝ) ^ 2 := by exact_mod_cast hform
  have hPowIdentity_9 : -|(measureInProof_22 : ℝ) * ν₁| ≤ 2 * (measureInProof_22 * ν₁ * x) := by
    have : |2 * ((measureInProof_22 : ℝ) * ν₁ * x)| ≤ |(measureInProof_22 : ℝ) * ν₁| := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [abs_nonneg ((measureInProof_22 : ℝ) * ν₁)]
    linarith [neg_abs_le (2 * ((measureInProof_22 : ℝ) * ν₁ * x))]
  have hxy : 1 ≤ x ^ 2 + y ^ 2 := by nlinarith
  have hsq : 1 ≤ ‖(measureInProof_22 : ℂ) + ν₁ * τ‖ ^ 2 := by
    rw [hvImpl]
    nlinarith [mul_le_mul_of_nonneg_left hxy (sq_nonneg (ν₁ : ℝ))]
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    nlinarith [norm_nonneg ((measureInProof_22 : ℂ) + ν₁ * τ)]
  · rw [hvImpl]
    have hM0Impl : |(measureInProof_22 : ℝ)| ≤ M := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h0
    have hM1 : |(ν₁ : ℝ)| ≤ M := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h1
    have hA : |(measureInProof_22 : ℝ) + ν₁ * x| ≤ 3 / 2 * M := by
      calc |(measureInProof_22 : ℝ) + ν₁ * x| ≤ |(measureInProof_22 : ℝ)| + |(ν₁ : ℝ)| * |x| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ M + M * (1 / 2) := by gcongr
        _ = 3 / 2 * M := by ring
    have hA2 : ((measureInProof_22 : ℝ) + ν₁ * x) ^ 2 ≤ 9 / 4 * (M : ℝ) ^ 2 := by
      have := sq_abs ((measureInProof_22 : ℝ) + ν₁ * x)
      nlinarith [abs_nonneg ((measureInProof_22 : ℝ) + ν₁ * x)]
    have hB2 : ((ν₁ : ℝ) * y) ^ 2 ≤ (M : ℝ) ^ 2 * y ^ 2 := by
      rw [mul_pow]
      have : (ν₁ : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hM1 2
      exact mul_le_mul_of_nonneg_right this (sq_nonneg y)
    have hyyImpl : y ^ 2 ≤ l * |y| := by
      rw [← sq_abs]; nlinarith [abs_nonneg y]
    have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hyyImpl hM2, mul_le_mul_of_nonneg_left hy2 hM2]

end PeriodPairNatAbsCondition

end Corollaries.EllipticTranscendence.PeriodPairLatticeTheory
