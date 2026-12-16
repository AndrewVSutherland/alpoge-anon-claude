module
public import P.EllipticGaloisImages.LatticeIsogenies.XIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.MultipliersDistinct

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma mulIdentity_1136 (k : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    detInProof_2 (k • X) τ = k * detInProof_2 X τ := by
  unfold detInProof_2
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow]
  rw [show (k : ℂ) * X 1 0 * τ + k * X 1 1 = k * (X 1 0 * τ + X 1 1) by ring, mul_div_mul_comm, sq,
    mul_self_div_self]

private lemma nullCondition_8 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : NullCondition X τ₁ τ₂) {k : ℤ}
    (hk : k ≠ 0) : NullCondition (k • X) τ₁ τ₂ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (by positivity) hX.1
  · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
    linear_combination (k : ℂ) * hX.2

private lemma nullCondition_9 (τ : ℍ) : NullCondition 1 τ τ :=
  ⟨by simp, by simp⟩

theorem xIdentity_86 {τ₁ τ₂ : ℍ}
    (hcmImpl : ∀ α : ℂ, (∀ ω ∈ (periodPair_3 τ₁).lattice, α * ω ∈ (periodPair_3 τ₁).lattice) → ∃ n : ℤ, α = n)
    (h : ∃ X, NullCondition X τ₁ τ₂) :
    ∃ X₀, NullCondition X₀ τ₁ τ₂ ∧ ∀ X, NullCondition X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀ := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨β₀, hβ₀, hValueNeZero_43, hgen⟩ := multipliersDistinct hcmImpl
    (multipliersMembership hX) (valueNeZero_58 hX)
  obtain ⟨X₀, hValuationIdentity_3, hμ₀⟩ := nullConditionIdentity_2 hβ₀ hValueNeZero_43
  refine ⟨X₀, hValuationIdentity_3, fun Y hY ↦ ?_⟩
  obtain ⟨k, hk⟩ := hgen _ (multipliersMembership hY)
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    exact valueNeZero_58 hY (by simpa using hk)
  refine ⟨k, xIdentity_113 hY (nullCondition_8 hValuationIdentity_3 hk0Impl) ?_⟩
  rw [mulIdentity_1136, hμ₀, hk]

theorem xIdentity_96 {τ : ℍ}
    (hcmImpl : ∀ α : ℂ, (∀ ω ∈ (periodPair_3 τ).lattice, α * ω ∈ (periodPair_3 τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : NullCondition X τ τ) : ∃ c : ℤ, X = c • 1 := by
  obtain ⟨c, hc⟩ := hcmImpl _ (multipliersMembership hX)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact valueNeZero_58 hX (by simpa using hc)
  refine ⟨c, xIdentity_113 hX (nullCondition_8 (nullCondition_9 τ) hc0) ?_⟩
  rw [mulIdentity_1136, hc]
  simp [detInProof_2]

end Corollaries.LargeModPImage
