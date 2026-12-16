module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

private lemma toBlocksCast {g : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
        (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 hγ)
  simp only [Matrix.map_mul, transpose_map, Matrix.map_J] at h
  rw [← fromBlocks_toBlocks (γ.map (Int.castRingHom ℂ)), Matrix.J, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h11Impl, h12, h21, memComplSingletonIff_2⟩ := fromBlocks_inj.1 h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero] at h11Impl h12 h21 memComplSingletonIff_2
  have e11 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₁ = γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) := rfl
  have e12Impl : (γ.map (Int.castRingHom ℂ)).toBlocks₁₂ = γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := rfl
  have e21 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₁ = γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) := rfl
  have e22 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₂ = γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := rfl
  simp only [e11, e12Impl, e21, e22] at h11Impl h12 h21 memComplSingletonIff_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← neg_eq_zero, ← h11Impl]
    noncomm_ring
  · rw [← sub_eq_zero, ← neg_eq_zero, ← memComplSingletonIff_2]
    noncomm_ring
  · have hValuationIdentity_11 := congrArg Neg.neg h12
    rw [neg_neg] at hValuationIdentity_11
    rw [← hValuationIdentity_11]
    noncomm_ring
  · rw [← h21]
    noncomm_ring

private lemma addEqSub_12 {g : ℕ} {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (hDA : Dᵀ * A - Bᵀ * C = 1) (W Z : Matrix (Fin g) (Fin g) ℂ) :
    (A * W + B)ᵀ * (C * Z + D) - (C * W + D)ᵀ * (A * Z + B) = Wᵀ - Z := by
  simp only [transpose_add, transpose_mul]
  calc _ = Wᵀ * (Aᵀ * C - Cᵀ * A) * Z + Wᵀ * (Aᵀ * D - Cᵀ * B) - (Dᵀ * A - Bᵀ * C) * Z +
        (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    _ = Wᵀ - Z := by rw [hAC, hBD, hAD, hDA]; noncomm_ring

private lemma starRingEndEqOfRealHom {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℂ) :
    Y - Y.map (starRingEnd ℂ) = (2 * I) • (Y.map Complex.im).map Complex.ofRealHom := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.sub_conj]
  push_cast
  ring

private lemma starRingEndToBlocks_2 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixInProof_79 γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [matrixInProof_79, Matrix.mul_apply, map_sum]

private lemma starRingEndToBlocks {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixInProof_98 γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [matrixInProof_98, Matrix.mul_apply, map_sum]

theorem detIsEmptyOrNonempty : MatrixSymplecticGroupCondition_21 := by
  intro g γ hγ τ hτ
  obtain ⟨hAC, hBD, hAD, hDA⟩ := toBlocksCast hγ
  by_cases hdetImpl : (matrixInProof_79 γ τ).det = 0
  · rcases isEmpty_or_nonempty (Fin g) with hg | hg
    · rw [det_isEmpty] at hdetImpl
      exact absurd hdetImpl one_ne_zero
    · have hinv : (matrixInProof_79 γ τ)⁻¹ = 0 :=
        nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact hdetImpl)
      rw [matrixInProof_70, hinv, Matrix.mul_zero, hdetImpl]
      simp
  · have hu : IsUnit (matrixInProof_79 γ τ).det := isUnit_iff_ne_zero.2 hdetImpl
    have tendstoAtTop_25 : τᵀ = τ := hτ.1
    have hStarRingEndIdentity_10 : (τ.map (starRingEnd ℂ))ᵀ = τ.map (starRingEnd ℂ) := by
      rw [← transpose_map, tendstoAtTop_25]
    have h1 := addEqSub_12 hAC hBD hAD hDA (τ.map (starRingEnd ℂ)) τ
    have h2 := addEqSub_12 hAC hBD hAD hDA (τ.map (starRingEnd ℂ))
      (τ.map (starRingEnd ℂ))
    rw [hStarRingEndIdentity_10, sub_self, sub_eq_zero, ← starRingEndToBlocks, ← starRingEndToBlocks_2] at h2
    rw [hStarRingEndIdentity_10, ← starRingEndToBlocks, ← matrixInProof_79, ← matrixInProof_98,
      ← starRingEndToBlocks_2] at h1
    have hStarRingEndIdentity_4 : ((matrixInProof_79 γ τ).map (starRingEnd ℂ)).det =
        starRingEnd ℂ (matrixInProof_79 γ τ).det :=
      (RingHom.map_det (starRingEnd ℂ) _).symm
    have hubImpl : IsUnit ((matrixInProof_79 γ τ).map (starRingEnd ℂ)).det := by
      rw [hStarRingEndIdentity_4, isUnit_iff_ne_zero, map_ne_zero]
      exact hdetImpl
    have hXLePow : matrixInProof_70 γ τ * matrixInProof_79 γ τ = matrixInProof_98 γ τ :=
      nonsing_inv_mul_cancel_right _ _ hu
    have eqnsInProof_3 : (matrixInProof_70 γ τ).map (starRingEnd ℂ) =
        (matrixInProof_98 γ τ).map (starRingEnd ℂ) *
          ((matrixInProof_79 γ τ).map (starRingEnd ℂ))⁻¹ := by
      rw [← hXLePow, Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ hubImpl]
    have key : ((matrixInProof_79 γ τ).map (starRingEnd ℂ))ᵀ *
        (matrixInProof_70 γ τ - (matrixInProof_70 γ τ).map (starRingEnd ℂ)) *
          matrixInProof_79 γ τ = τ - τ.map (starRingEnd ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ (matrixInProof_70 γ τ), hXLePow, eqnsInProof_3,
        ← Matrix.mul_assoc, ← h2, mul_nonsing_inv_cancel_right _ _ hubImpl, ← neg_sub, h1, neg_sub]
    have hd := congrArg Matrix.det key
    have hRealEqTrue : ∀ Y : Matrix (Fin g) (Fin g) ℝ,
        (Y.map Complex.ofRealHom).det = ((Y.det : ℝ) : ℂ) := fun Y => (RingHom.map_det _ Y).symm
    rw [det_mul, det_mul, det_transpose, starRingEndEqOfRealHom, starRingEndEqOfRealHom, det_smul, det_smul, hStarRingEndIdentity_4,
      hRealEqTrue, hRealEqTrue] at hd
    have hMulNeMulNeZero : (2 * I) ^ Fintype.card (Fin g) ≠ 0 := pow_ne_zero _ (by simp)
    have h3 : ((‖(matrixInProof_79 γ τ).det‖ ^ 2 *
        ((matrixInProof_70 γ τ).map Complex.im).det : ℝ) : ℂ) = ((τ.map Complex.im).det : ℝ) := by
      apply mul_left_cancel₀ hMulNeMulNeZero
      rw [← hd]
      push_cast
      rw [← Complex.mul_conj']
      ring
    have hn : ‖(matrixInProof_79 γ τ).det‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hdetImpl)
    rw [eq_div_iff hn, ← Complex.ofReal_injective h3]
    ring
