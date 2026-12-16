module
public import P.EllipticGaloisImages.LatticeIsogenies.MulIdentity

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem addIff_21 (τ : ℍ) {m k m' k' : ℤ} :
    (m : ℂ) + k * τ = m' + k' * τ ↔ m = m' ∧ k = k' := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  have himImpl := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, zero_add, add_zero] at himImpl
  have hk : k = k' := by exact_mod_cast mul_right_cancel₀ τ.im_pos.ne' himImpl
  subst hk
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

theorem latticeIffAdd_2 {τ : ℍ} {ω : ℂ} :
    ω ∈ (periodPair_3 τ).lattice ↔ ∃ m k : ℤ, ω = m + k * τ := by
  rw [PeriodPair.mem_lattice]
  exact ⟨fun ⟨m, k, h⟩ ↦ ⟨m, k, by rw [← h]; simp [periodPair_3]⟩,
    fun ⟨m, k, h⟩ ↦ ⟨m, k, by rw [h]; simp [periodPair_3]⟩⟩

theorem latticeIffAdd {Λ : PeriodPair} {c : ℂ} {τ : ℍ}
    (hΛ : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (periodPair_3 τ).lattice, z = c * ω) (z : ℂ) :
    z ∈ Λ.lattice ↔ ∃ m k : ℤ, z = c * (m + k * τ) := by
  rw [hΛ]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    obtain ⟨m, k, rfl⟩ := latticeIffAdd_2.mp hω
    exact ⟨m, k, rfl⟩
  · rintro ⟨m, k, rfl⟩
    exact ⟨_, latticeIffAdd_2.mpr ⟨m, k, rfl⟩, rfl⟩

theorem mulIdentity_724 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : NullCondition X τ₁ τ₂) :
    detInProof_2 X τ₁ = X 0 0 - X 1 0 * τ₂ ∧ detInProof_2 X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  have hD : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := fun hD ↦
    valueNeZero_58 hX (by rw [detInProof_2, hD, div_zero])
  have hdetImpl : (X.det : ℂ) = X 0 0 * X 1 1 - X 0 1 * X 1 0 := by
    rw [det_fin_two]
    push_cast
    ring
  have h := hX.2
  constructor
  · rw [detInProof_2, div_eq_iff hD, hdetImpl]
    linear_combination (-(X 1 0 : ℂ)) * h
  · rw [detInProof_2, div_mul_eq_mul_div, div_eq_iff hD, hdetImpl]
    linear_combination (X 1 1 : ℂ) * h

theorem mulIdentity_735 (k : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    detInProof_2 (k • X) τ = k * detInProof_2 X τ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [detInProof_2]
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  simp only [detInProof_2, det_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul,
    Int.cast_mul, Int.cast_pow]
  rw [show (k : ℂ) * X 1 0 * τ + k * X 1 1 = k * (X 1 0 * τ + X 1 1) by ring, pow_two, mul_assoc,
    mul_div_mul_left _ _ hk', mul_div_assoc]

theorem isUnitInProof_59 {τ₁ τ₂ : ℍ} {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hValuationIdentity_3 : NullCondition X₀ τ₁ τ₂) (hgen : ∀ X, NullCondition X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀) (d : ℤ)
    (hd : ∀ i j, d ∣ X₀ i j) : IsUnit d := by
  choose Y hY using hd
  set X' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of Y with matrixInProof_987
  have hX : X₀ = d • X' := by
    ext i j
    simp [X', hY i j]
  have hdetImpl : X₀.det = d ^ 2 * X'.det := by rw [hX, det_smul, Fintype.card_fin]
  have hpos : 0 < X'.det := pos_of_mul_pos_right (hdetImpl ▸ hValuationIdentity_3.1) (sq_nonneg d)
  have hd0Impl : (d : ℂ) ≠ 0 := by
    rintro h0
    rw [Int.cast_eq_zero] at h0
    have h1 := hValuationIdentity_3.1
    rw [hdetImpl, h0] at h1
    simp at h1
  have hX' : NullCondition X' τ₁ τ₂ := by
    refine ⟨hpos, mul_left_cancel₀ hd0Impl ?_⟩
    have h2 := hValuationIdentity_3.2
    simp only [hY] at h2
    push_cast at h2
    simp only [X', of_apply]
    linear_combination h2
  obtain ⟨k, hk⟩ := hgen X' hX'
  have h3 : X'.det = (k * d) ^ 2 * X'.det := by
    conv_lhs => rw [hk, hX, smul_smul, det_smul, Fintype.card_fin]
  have h4 : (k * d) ^ 2 = 1 := mul_right_cancel₀ hpos.ne' (h3.symm.trans (one_mul _).symm)
  exact isUnit_of_dvd_one ⟨k ^ 2 * d, by linear_combination (-1 : ℤ) * h4⟩

end Corollaries.LargeModPImage
