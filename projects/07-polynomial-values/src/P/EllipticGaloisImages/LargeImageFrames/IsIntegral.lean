module
public import P.EllipticGaloisImages.LargeImageFrames.ExistsIsSquare
public import P.EllipticGaloisImages.LargeImageFrames.CorollariesSumCongr
public import P.EllipticGaloisImages.LargeImageFrames.PeriodPair

@[expose] public section

namespace Corollaries

open UpperHalfPlane

theorem isIntegralInProof_72 {τ : ℍ} {μ : ℂ} (hμ : μ ≠ 0) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n)
    (h : ∀ ω ∈ (periodPair_10 τ μ hμ).lattice, α * ω ∈ (periodPair_10 τ μ hμ).lattice) :
    IsIntegral ℤ (modularFormDiscriminant τ) := by
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp (h _ (periodPair_10 τ μ hμ).ω₁_mem_lattice)
  obtain ⟨r, s, hrs⟩ := PeriodPair.mem_lattice.mp (h _ (periodPair_10 τ μ hμ).ω₂_mem_lattice)
  simp only [periodPair_10] at hpq hrs
  have hMulRightCancelIdentity_3 : α = p + q * τ := mul_right_cancel₀ hμ (by linear_combination -hpq)
  have hMulEqMulLeftCancel : α * τ = r + s * τ := mul_left_cancel₀ hμ (by linear_combination -hrs)
  have hq : q ≠ 0 := by
    rintro rfl
    exact hα p (by simpa using hMulRightCancelIdentity_3)
  have logbInProof_3 : (q : ℂ) * τ ^ 2 + (p - s) * τ - r = 0 := by
    rw [hMulRightCancelIdentity_3] at hMulEqMulLeftCancel
    linear_combination hMulEqMulLeftCancel
  have hdisc : (p + s) ^ 2 < 4 * (p * s - q * r) := by
    have hy := τ.im_pos
    have hreImpl : (q : ℝ) * (τ.re * τ.re - τ.im * τ.im) + (p - s) * τ.re - r = 0 := by
      simpa [pow_two] using congrArg Complex.re logbInProof_3
    have himImpl : (q : ℝ) * (τ.re * τ.im + τ.im * τ.re) + (p - s) * τ.im = 0 := by
      simpa [pow_two] using congrArg Complex.im logbInProof_3
    have hx : 2 * (q : ℝ) * τ.re + (p - s) = 0 := by
      have : τ.im * (2 * (q : ℝ) * τ.re + (p - s)) = 0 := by linear_combination himImpl
      exact (mul_eq_zero.mp this).resolve_left hy.ne'
    have hkeyImpl : ((p : ℝ) - s) ^ 2 + 4 * q * r + 4 * (q * τ.im) ^ 2 = 0 := by
      linear_combination (-4 * (q : ℝ)) * hreImpl + (2 * (q : ℝ) * τ.re + (p - s)) * hx
    have hpos : 0 < ((q : ℝ) * τ.im) ^ 2 := by
      have : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
      positivity
    have hR : ((p : ℝ) + s) ^ 2 < 4 * (p * s - q * r) := by nlinarith
    exact_mod_cast hR
  obtain ⟨n, hn⟩ := existsIsSquare hdisc
  refine corollariesInProof_147 !![s + n, r; q, p + n] ?_ τ ?_
  · rw [Matrix.det_fin_two_of]
    convert hn using 2
    ring
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_add]
    linear_combination -logbInProof_3

end Corollaries
