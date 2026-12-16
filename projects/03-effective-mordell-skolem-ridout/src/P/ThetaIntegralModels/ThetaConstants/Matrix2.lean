module
public import P.ThetaIntegralModels.ThetaConstants.Siegel
public import Mathlib.LinearAlgebra.SymplecticGroup

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def matrixInProof_238 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₂₂.map ((↑) : ℤ → ℂ)

def matrixInProof_294 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)) * (matrixInProof_238 γ τ)⁻¹

private def matrixInProof_770 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)

private lemma matrixIdentity_962 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_294 γ τ = matrixInProof_770 γ τ * (matrixInProof_238 γ τ)⁻¹ := rfl

private def imC (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (Z.map Complex.im).map ((↑) : ℝ → ℂ)

private lemma addEqSub_7 {R : Type*} [CommRing R] {A B C D σ τ : Matrix (Fin g) (Fin g) R}
    (h₁ : Aᵀ * C = Cᵀ * A) (h₂ : Bᵀ * D = Dᵀ * B) (h₃ : Aᵀ * D - Cᵀ * B = 1) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have h₄ : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose h₃
  calc _ = σ * (Cᵀ * A - Aᵀ * C) * τ - σ * (Aᵀ * D - Cᵀ * B) + (Dᵀ * A - Bᵀ * C) * τ
        + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
    _ = τ - σ := by rw [h₁, h₂, h₃, h₄, sub_self, sub_self]; noncomm_ring

private lemma oneIdentity_340 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) =
        (γ.toBlocks₂₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) ∧
      (γ.toBlocks₁₂.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) =
        (γ.toBlocks₂₂.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map ((↑) : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) -
        (γ.toBlocks₂₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map ((↑) : ℤ → ℂ) = 1 := by
  rw [← fromBlocks_toBlocks γ, SymplecticGroup.fromBlocks_mem_iff] at hγ
  obtain ⟨h₁, h₂, h₃⟩ := hγ
  have e : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      (X.map ((↑) : ℤ → ℂ))ᵀ * Y.map ((↑) : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix (Xᵀ * Y) := by
    intro X Y
    rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, transpose_map]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e, e, h₁]
  · rw [e, e, h₂]
  · rw [e, e, ← map_sub, h₃, map_one]

private lemma castInProof_26 (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map ((↑) : ℤ → ℂ))ᴴ = (X.map ((↑) : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private lemma subEqImC {Z : Matrix (Fin g) (Fin g) ℂ} (hZImpl : Z.IsSymm) :
    Z - Zᴴ = (2 * I) • imC Z := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, hZImpl.apply i j]
  apply Complex.ext
  · simp [imC]
  · simp [imC]; ring

private lemma starIdentity_64 (Z : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    (star w ⬝ᵥ (imC Z *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, imC, Complex.re_sum, map_apply, Pi.star_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma starPos_3 {Z : Matrix (Fin g) (Fin g) ℂ} (hZImpl : (Z.map Complex.im).PosDef)
    {w : Fin g → ℂ} (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (imC Z *ᵥ w)).re := by
  rw [starIdentity_64]
  have q : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ ((Z.map Complex.im) *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (hZImpl.dotProduct_mulVec_pos hx).le
  by_cases ha : (fun i => (w i).re) = 0
  · have hb : (fun i => (w i).im) ≠ 0 := by
      intro hb
      apply hw
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    have := hZImpl.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).re)]
  · have := hZImpl.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).im)]

private lemma matrixEqSub_9 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixInProof_238 γ τ)ᴴ * matrixInProof_770 γ τ - (matrixInProof_770 γ τ)ᴴ * matrixInProof_238 γ τ = τ - τᴴ := by
  obtain ⟨h₁, h₂, h₃⟩ := oneIdentity_340 hγ
  simp only [matrixInProof_238, matrixInProof_770, conjTranspose_add, conjTranspose_mul, castInProof_26]
  exact addEqSub_7 h₁ h₂ h₃

private lemma matrixIdentity_1328 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (matrixInProof_238 γ τ)ᵀ * matrixInProof_770 γ τ = (matrixInProof_770 γ τ)ᵀ * matrixInProof_238 γ τ := by
  obtain ⟨h₁, h₂, h₃⟩ := oneIdentity_340 hγ
  have := addEqSub_7 (σ := τ) (τ := τ) h₁ h₂ h₃
  rw [sub_self, sub_eq_zero] at this
  simpa only [matrixInProof_238, matrixInProof_770, transpose_add, transpose_mul, hτ.eq] using this

theorem matrixNeZero_56 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    (matrixInProof_238 γ τ).det ≠ 0 := by
  intro hdetImpl
  obtain ⟨v, hvImpl, hZInProof⟩ := exists_mulVec_eq_zero_iff.2 hdetImpl
  have key := matrixEqSub_9 hγ τ
  rw [subEqImC hτ.1] at key
  have h0 : star v ⬝ᵥ (((matrixInProof_238 γ τ)ᴴ * matrixInProof_770 γ τ - (matrixInProof_770 γ τ)ᴴ * matrixInProof_238 γ τ) *ᵥ v)
      = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hZInProof, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, hZInProof, star_zero, zero_dotProduct]
  rw [key, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · simp at h0
  · have := starPos_3 hτ.2 hvImpl
    rw [h0] at this
    simp at this

private lemma matrixIsSymm_13 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    (matrixInProof_294 γ τ).IsSymm := by
  have hM : IsUnit (matrixInProof_238 γ τ).det := isUnit_iff_ne_zero.2 (matrixNeZero_56 hγ hτ)
  have flipCondition_12 : IsUnit (matrixInProof_238 γ τ)ᵀ.det := by rwa [det_transpose]
  have h := matrixIdentity_1328 hγ hτ.1
  rw [IsSymm, matrixIdentity_962, transpose_mul, transpose_nonsing_inv]
  calc ((matrixInProof_238 γ τ)ᵀ)⁻¹ * (matrixInProof_770 γ τ)ᵀ
      = ((matrixInProof_238 γ τ)ᵀ)⁻¹ * ((matrixInProof_770 γ τ)ᵀ * matrixInProof_238 γ τ) * (matrixInProof_238 γ τ)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
    _ = ((matrixInProof_238 γ τ)ᵀ)⁻¹ * ((matrixInProof_238 γ τ)ᵀ * matrixInProof_770 γ τ) * (matrixInProof_238 γ τ)⁻¹ := by
        rw [h]
    _ = matrixInProof_770 γ τ * (matrixInProof_238 γ τ)⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ flipCondition_12, Matrix.one_mul]

private lemma imCEqMatrix {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    imC (matrixInProof_294 γ τ) = ((matrixInProof_238 γ τ)⁻¹)ᴴ * imC τ * (matrixInProof_238 γ τ)⁻¹ := by
  have hM : IsUnit (matrixInProof_238 γ τ).det := isUnit_iff_ne_zero.2 (matrixNeZero_56 hγ hτ)
  have h1 : ∀ X : Matrix (Fin g) (Fin g) ℂ,
      ((matrixInProof_238 γ τ)⁻¹)ᴴ * ((matrixInProof_238 γ τ)ᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ hM, conjTranspose_one,
      Matrix.one_mul]
  have key := matrixEqSub_9 hγ τ
  rw [subEqImC hτ.1] at key
  have e : (2 * I) • imC (matrixInProof_294 γ τ) =
      (2 * I) • (((matrixInProof_238 γ τ)⁻¹)ᴴ * imC τ * (matrixInProof_238 γ τ)⁻¹) := by
    calc (2 * I) • imC (matrixInProof_294 γ τ) = matrixInProof_294 γ τ - (matrixInProof_294 γ τ)ᴴ :=
          (subEqImC (matrixIsSymm_13 hγ hτ)).symm
      _ = ((matrixInProof_238 γ τ)⁻¹)ᴴ * ((matrixInProof_238 γ τ)ᴴ * matrixInProof_770 γ τ -
            (matrixInProof_770 γ τ)ᴴ * matrixInProof_238 γ τ) * (matrixInProof_238 γ τ)⁻¹ := by
          simp only [matrixIdentity_962, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
            mul_nonsing_inv _ hM, Matrix.mul_one, h1]
      _ = (2 * I) • (((matrixInProof_238 γ τ)⁻¹)ᴴ * imC τ * (matrixInProof_238 γ τ)⁻¹) := by
          rw [key, Matrix.mul_smul, Matrix.smul_mul]
  exact smul_right_injective _ (by simp) e

theorem siegelMatrix_3 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) : SiegelImpl (matrixInProof_294 γ τ) := by
  refine ⟨matrixIsSymm_13 hγ hτ, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (matrixIsSymm_13 hγ hτ).map _
  · have hM : IsUnit (matrixInProof_238 γ τ).det :=
      isUnit_iff_ne_zero.2 (matrixNeZero_56 hγ hτ)
    have hw : (matrixInProof_238 γ τ)⁻¹ *ᵥ (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      have h2 := congrArg (matrixInProof_238 γ τ *ᵥ ·) h0
      simp only [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec, mulVec_zero] at h2
      funext i
      simpa using congrFun h2 i
    have hpos := starPos_3 hτ.2 hw
    have e := starIdentity_64 (matrixInProof_294 γ τ) (fun i => (x i : ℂ))
    rw [imCEqMatrix hγ hτ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec] at e
    simp only [Complex.ofReal_re, Complex.ofReal_im] at e
    rw [e] at hpos
    rw [star_trivial]
    simpa using hpos

theorem matrixEqDet_7 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    ((matrixInProof_294 γ τ).map Complex.im).det * ‖(matrixInProof_238 γ τ).det‖ ^ 2 = (τ.map Complex.im).det := by
  have hM : IsUnit (matrixInProof_238 γ τ).det := isUnit_iff_ne_zero.2 (matrixNeZero_56 hγ hτ)
  have hdetImpl : ∀ Z : Matrix (Fin g) (Fin g) ℂ, ((Z.map Complex.im).det : ℂ) = (imC Z).det :=
    fun Z => Complex.ofRealHom.map_det _
  have hinv : (matrixInProof_238 γ τ)⁻¹.det * (matrixInProof_238 γ τ).det = 1 := by
    rw [← det_mul, nonsing_inv_mul _ hM, det_one]
  have hs : starRingEnd ℂ (matrixInProof_238 γ τ)⁻¹.det * starRingEnd ℂ (matrixInProof_238 γ τ).det = 1 := by
    rw [← map_mul, hinv, map_one]
  apply Complex.ofReal_injective
  push_cast
  rw [hdetImpl, hdetImpl, imCEqMatrix hγ hτ, det_mul, det_mul, det_conjTranspose, ← Complex.mul_conj',
    Complex.star_def]
  linear_combination (imC τ).det * (starRingEnd ℂ (matrixInProof_238 γ τ)⁻¹.det *
    starRingEnd ℂ (matrixInProof_238 γ τ).det) * hinv + (imC τ).det * hs

end Arithmetic.AbelianHeights
