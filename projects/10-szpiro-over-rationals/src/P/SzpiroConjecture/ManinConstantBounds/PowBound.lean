module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane

theorem addIdentity_769 (M : ℕ) (τ : ℍ) :
    ((matrixDetFinTwo M • τ : ℍ) : ℂ) = τ / ((M : ℂ) * τ + 1) := by
  rw [coe_specialLinearGroup_apply]
  simp [matrixDetFinTwo]

theorem mulLeNorm (M : ℕ) (τ : ℍ) : (M : ℝ) * τ.im ≤ ‖(M : ℂ) * τ + 1‖ := by
  have h := Complex.abs_im_le_norm ((M : ℂ) * τ + 1)
  have himImpl : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [himImpl, abs_of_nonneg (by positivity)] at h
  exact h

private theorem normSqIdentity (M : ℕ) (τ : ℍ) :
    (matrixDetFinTwo M • τ : ℍ).im = τ.im / Complex.normSq ((M : ℂ) * τ + 1) := by
  rw [← UpperHalfPlane.coe_im, addIdentity_769, Complex.div_im]
  have hreImpl : ((M : ℂ) * τ + 1).re = (M : ℝ) * τ.re + 1 := by simp
  have himImpl : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [hreImpl, himImpl, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  field_simp
  ring

theorem powBoundInProof_892 (M : ℕ) (hM : 1 ≤ M) (τ : ℍ)
    (h : |(M : ℝ) * τ.re + 1| ≤ M * τ.im) :
    1 / (2 * (M : ℝ) ^ 2 * τ.im) ≤ (matrixDetFinTwo M • τ : ℍ).im := by
  have hy : 0 < τ.im := τ.im_pos
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN : Complex.normSq ((M : ℂ) * τ + 1) = ((M : ℝ) * τ.re + 1) ^ 2 + ((M : ℝ) * τ.im) ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  have hsq : ((M : ℝ) * τ.re + 1) ^ 2 ≤ ((M : ℝ) * τ.im) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hpos : 0 < Complex.normSq ((M : ℂ) * τ + 1) := by
    rw [hN]
    have : 0 < ((M : ℝ) * τ.im) ^ 2 := by positivity
    positivity
  rw [normSqIdentity, div_le_div_iff₀ (by positivity) hpos, hN]
  nlinarith

end Corollaries
