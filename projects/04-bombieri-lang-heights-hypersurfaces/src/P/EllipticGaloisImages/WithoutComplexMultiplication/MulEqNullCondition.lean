module

public import P.EllipticGaloisImages.WithoutComplexMultiplication.ZModDetCondition

@[expose] public section

open scoped UpperHalfPlane

namespace NcardVolumeCondition

theorem mulEqNullCondition {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ} (hdetImpl : A₁.det = A₂.det)
    (htrImpl : A₁.trace = A₂.trace) {τ₁ τ₂ : ℍ}
    (logHeightLeFinrank : (A₁ 1 0 : ℂ) * τ₁ + A₁ 1 1 = A₂ 1 0 * τ₂ + A₂ 1 1) (hc : A₁ 1 0 ≠ 0) :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℤ, Y * A₁ = A₂ * Y ∧ NullCondition Y τ₁ τ₂ ∧
      Y.det = A₁ 1 0 * A₂ 1 0 := by
  have ht : A₁ 0 0 + A₁ 1 1 = A₂ 0 0 + A₂ 1 1 := by simpa [Matrix.trace_fin_two] using htrImpl
  have hd : A₁ 0 0 * A₁ 1 1 - A₁ 0 1 * A₁ 1 0 = A₂ 0 0 * A₂ 1 1 - A₂ 0 1 * A₂ 1 0 := by
    simpa [Matrix.det_fin_two] using hdetImpl
  have hValueEqZero_37 : (A₁ 0 0 : ℂ) + A₁ 1 1 = A₂ 0 0 + A₂ 1 1 := by exact_mod_cast ht
  have himImpl : (A₁ 1 0 : ℝ) * τ₁.im = A₂ 1 0 * τ₂.im := by simpa using congrArg Complex.im logHeightLeFinrank
  have hc' : (A₁ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  have hsq : 0 < (A₁ 1 0 : ℝ) ^ 2 * τ₁.im := mul_pos (by positivity) τ₁.im_pos
  have key : (A₁ 1 0 * A₂ 1 0 : ℝ) * τ₂.im = (A₁ 1 0 : ℝ) ^ 2 * τ₁.im := by
    linear_combination -(A₁ 1 0 : ℝ) * himImpl
  have hpos : (0 : ℝ) < A₁ 1 0 * A₂ 1 0 :=
    (pos_iff_pos_of_mul_pos (key ▸ hsq)).mpr τ₂.im_pos
  refine ⟨!![A₁ 1 0, A₂ 0 0 - A₁ 0 0; 0, A₂ 1 0], ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.eta_fin_two A₁, Matrix.eta_fin_two A₂]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · ring
    · linear_combination -hd + A₂ 0 0 * ht
    · linear_combination A₂ 1 0 * ht
  · simp only [Matrix.det_fin_two_of]
    exact_mod_cast (by linarith : (0 : ℝ) < A₁ 1 0 * A₂ 1 0 - (A₂ 0 0 - A₁ 0 0) * 0)
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination logHeightLeFinrank - hValueEqZero_37
  · simp [Matrix.det_fin_two_of]

end NcardVolumeCondition
