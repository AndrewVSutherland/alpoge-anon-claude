module
public import P.EllipticGaloisImages.LatticeIsogenies.MulIdentity

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}

private lemma aIdentity_134 {τ : ℍ} {a b a' b' : ℤ}
    (h : (a : ℂ) + b * τ = a' + b' * τ) : a = a' ∧ b = b' := by
  have himImpl := congrArg Complex.im h
  have hreImpl := congrArg Complex.re h
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, coe_re, coe_im, zero_mul, add_zero, zero_add, sub_zero] at himImpl hreImpl
  have hb : (b : ℝ) = b' := mul_right_cancel₀ τ.im_pos.ne' himImpl
  have ha : (a : ℝ) = a' := by rw [hb] at hreImpl; linarith
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

private lemma addNeZero_40 (hX : NullCondition X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h0
  obtain ⟨hd, hc⟩ := aIdentity_134 (τ := τ₁) (a := X 1 1) (b := X 1 0) (a' := 0) (b' := 0)
    (by push_cast; linear_combination h0)
  have hdetImpl := hX.1
  rw [Matrix.det_fin_two, hd, hc] at hdetImpl
  simp at hdetImpl

private lemma mulIdentity_889 (hX : NullCondition X τ₁ τ₂) :
    detInProof_2 X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [detInProof_2, div_eq_iff (addNeZero_40 hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma mulIdentity_1059 (hX : NullCondition X τ₁ τ₂) :
    detInProof_2 X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [detInProof_2, div_mul_eq_mul_div, div_eq_iff (addNeZero_40 hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem nullConditionIdentity_2 {τ₁ τ₂ : ℍ} {β : ℂ}
    (hβ : β ∈ multipliersInProof (periodPair_3 τ₁) (periodPair_3 τ₂)) (filterInProof_54 : β ≠ 0) :
    ∃ X, NullCondition X τ₁ τ₂ ∧ detInProof_2 X τ₁ = β := by
  obtain ⟨m, n, h₁⟩ := PeriodPair.mem_lattice.1 (hβ 1 (periodPair_3 τ₁).ω₁_mem_lattice)
  obtain ⟨m', n', h₂⟩ := PeriodPair.mem_lattice.1 (hβ _ (periodPair_3 τ₁).ω₂_mem_lattice)
  simp only [periodPair_3, mul_one] at h₁ h₂
  have hdetImpl : ((n' : ℂ) - n * τ₁) * β = m * n' - m' * n := by
    linear_combination (-(n' : ℂ)) * h₁ + (n : ℂ) * h₂
  have hcar : (m : ℂ) * τ₁ - m' = ((n' : ℂ) - n * τ₁) * τ₂ := by
    linear_combination (τ₁ : ℂ) * h₁ - h₂
  have hw : (n' : ℂ) - n * τ₁ ≠ 0 := by
    intro h0
    obtain ⟨hn', hn⟩ := aIdentity_134 (τ := τ₁) (a := n') (b := -n) (a' := 0) (b' := 0)
      (by push_cast; linear_combination h0)
    have hn0Impl : n = 0 := by omega
    subst hn0Impl hn'
    obtain ⟨-, hm⟩ := aIdentity_134 (τ := τ₁) (a := m') (b := 0) (a' := 0) (b' := m)
      (by push_cast at h₁ h₂ ⊢; linear_combination h₂ - (τ₁ : ℂ) * h₁)
    subst hm
    exact filterInProof_54 (by rw [← h₁]; simp)
  have hpos : 0 < ((n' : ℝ) - n * τ₁.re) ^ 2 + (n * τ₁.im) ^ 2 := by
    have h := Complex.normSq_pos.2 hw
    rw [Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_sub] at h
    nlinarith
  have hRealEqTrue : ((m : ℝ) * n' - m' * n) * τ₁.im =
      τ₂.im * (((n' : ℝ) - n * τ₁.re) ^ 2 + (n * τ₁.im) ^ 2) := by
    have himImpl := congrArg Complex.im hcar
    have hreImpl := congrArg Complex.re hcar
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_sub] at himImpl hreImpl
    linear_combination ((n' : ℝ) - n * τ₁.re) * himImpl + (n * τ₁.im) * hreImpl
  have hDetEqLtOfLtOfLe : (0 : ℝ) < m * n' - m' * n :=
    pos_of_mul_pos_left (hRealEqTrue ▸ mul_pos τ₂.im_pos hpos) τ₁.im_pos.le
  refine ⟨!![m, -m'; -n, n'], ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two_of]
    have : (0 : ℤ) < m * n' - m' * n := by exact_mod_cast hDetEqLtOfLtOfLe
    linarith
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination hcar
  · rw [detInProof_2, div_eq_iff, Matrix.det_fin_two_of]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination -hdetImpl
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      contrapose! hw
      linear_combination hw

theorem xIdentity_113 {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : NullCondition X τ₁ τ₂)
    (hX' : NullCondition X' τ₁ τ₂) (h : detInProof_2 X τ₁ = detInProof_2 X' τ₁) : X = X' := by
  have h₁ : (X 0 0 : ℂ) - X 1 0 * τ₂ = X' 0 0 - X' 1 0 * τ₂ := by
    rw [← mulIdentity_889 hX, ← mulIdentity_889 hX', h]
  have h₂ : (X 1 1 : ℂ) * τ₂ - X 0 1 = X' 1 1 * τ₂ - X' 0 1 := by
    rw [← mulIdentity_1059 hX, ← mulIdentity_1059 hX', h]
  obtain ⟨ha, hc⟩ := aIdentity_134 (τ := τ₂) (a := X 0 0) (b := -X 1 0) (a' := X' 0 0)
    (b' := -X' 1 0) (by push_cast; linear_combination h₁)
  obtain ⟨hb, hd⟩ := aIdentity_134 (τ := τ₂) (a := -X 0 1) (b := X 1 1) (a' := -X' 0 1)
    (b' := X' 1 1) (by push_cast; linear_combination h₂)
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · simpa using hb
  · simpa using hc
  · exact hd

end Corollaries.LargeModPImage
