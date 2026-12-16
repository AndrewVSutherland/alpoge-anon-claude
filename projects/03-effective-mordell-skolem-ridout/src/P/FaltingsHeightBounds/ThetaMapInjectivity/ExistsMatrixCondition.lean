module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition6

@[expose] public section

namespace Arithmetic.AbelianHeights

open Matrix

theorem hcongLeRfl (g M : ℕ) (hmul : MatrixSymplecticGroupCondition_9)
    (hfin : MatrixSymplecticGroupCondition_10) (matrixCondition_94 : MatrixCondition_36)
    (hcong : MatrixCondition_47 g M) : MatrixSiegelCondition_175 g M := by
  intro γ τ hγ hτ hfix
  rcases hcong γ hγ with h | h
  · left
    obtain ⟨k, hk, hpowImpl⟩ := hfin g γ τ hγ.1 hτ hfix
    exact matrixCondition_94 _ γ 3 k le_rfl hk hpowImpl h
  · right
    have hneg : -γ ∈ symplecticGroup (Fin g) ℤ := SymplecticGroup.neg_mem hγ.1
    have hCastToBlocks : matrixInProof_64 (-γ) τ = τ := by
      rw [(hmul g γ γ τ hγ.1 hγ.1 hτ).2]
      exact hfix
    obtain ⟨k, hk, hpowImpl⟩ := hfin g (-γ) τ hneg hτ hCastToBlocks
    have h1 : -γ = 1 := matrixCondition_94 _ (-γ) 3 k le_rfl hk hpowImpl h
    rw [← neg_neg γ, h1]

theorem matrixIdentity_375 (hB : MatrixIsSymmCondition_2) (hE : MatrixSiegelCondition_67)
    (liftInProof_39 : MatrixSiegelCondition_48) (hdescInProof_3 : MatrixSiegelCondition_52) (haffine : MatrixSiegelCondition_32)
    (hInj : MatrixSiegelCondition_17) (hJImpl : MatrixSiegelCondition_36) (g : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
      ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → SiegelImpl τ' → ExpCondition_9 M τ τ' →
        ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
          ArithmeticAbelianHeightsCondition_3 (M * 2) γ ∧ τ' = matrixInProof_64 γ τ := by
  obtain ⟨K, hK, hEImpl⟩ := hE g 2 le_rfl
  refine ⟨K, hK, fun M hM hdivImpl τ τ' hτ hτ' hprop => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ hdivImpl
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ hdivImpl
  have isOfFinAddOrderInProof_6 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 hprop
  obtain ⟨F, finiteDimensionalInProof_43, hF⟩ := liftInProof_39 g 2 τ τ' le_rfl hτ hτ' (hEImpl M hM hKM τ τ' hτ hτ' isOfFinAddOrderInProof_6)
  have hper := hdescInProof_3 g 2 τ τ' F le_rfl hτ hτ' finiteDimensionalInProof_43.continuous hF
  obtain ⟨R, b, hRb⟩ := haffine g 2 τ F two_pos hτ finiteDimensionalInProof_43 hper
  have hF' : ∀ z, ExpCondition_8 2 τ τ' z (R *ᵥ z + b) := fun z => by
    rw [← hRb z]
    exact hF z
  have hlab : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ elimCexp τ M p q + b =
      elimCexp τ' M p q + ((2 : ℕ) : ℂ) • toAffinePoint_3 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (elimCexp τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := isOfFinAddOrderInProof_6 p q
    refine hInj g 2 τ' _ _ le_rfl hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact hJImpl g 2 M τ τ' R b le_rfl hM h2 hτ hτ' hF' hlab

theorem existsMatrixIdentityHaffine (hB : MatrixIsSymmCondition_2) (hE : MatrixSiegelCondition_67)
    (liftInProof_39 : MatrixSiegelCondition_48) (hdescInProof_3 : MatrixSiegelCondition_52) (haffine : MatrixSiegelCondition_32)
    (hInj : MatrixSiegelCondition_17) (hJImpl : MatrixSiegelCondition_36) (hS : MatrixSymplecticGroupCondition_24)
    (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → MatrixSiegelCondition_120 g M := by
  obtain ⟨K, hK, hC⟩ := matrixIdentity_375 hB hE liftInProof_39 hdescInProof_3 haffine hInj hJImpl g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM hdivImpl τ τ' hτ hτ' hprop => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ'⟩ :=
    hC M hM (dvd_trans ⟨K₂, rfl⟩ hdivImpl) τ τ' hτ hτ' hprop
  refine ⟨γ, hS' M hM (dvd_trans ⟨2 * K, by ring⟩ hdivImpl)
    (dvd_trans ⟨K * K₂, by ring⟩ hdivImpl) γ τ hγ hcong hτ ?_, hτ'⟩
  rw [← hτ']
  exact hprop

theorem existsMatrixCondition_2 (hB : MatrixIsSymmCondition_2)
    (hE : MatrixSiegelCondition_67) (liftInProof_39 : MatrixSiegelCondition_48) (hdescInProof_3 : MatrixSiegelCondition_52)
    (haffine : MatrixSiegelCondition_32) (hInj : MatrixSiegelCondition_17) (hJImpl : MatrixSiegelCondition_36)
    (dvdTrans_4 : MatrixSymplecticGroupCondition_8) (hmul : MatrixSymplecticGroupCondition_9) (honeImpl : MatrixMatrixCondition_10)
    (hgen : MatrixSiegelCondition_117) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → MatrixCondition_47 g M := by
  obtain ⟨K, hK, hC⟩ := matrixIdentity_375 hB hE liftInProof_39 hdescInProof_3 haffine hInj hJImpl g
  obtain ⟨τ₀, isSymmInProof_32, transcendentalAlgebraMap_9⟩ := hgen g
  refine ⟨2 * K * 3, by positivity, fun M hM hdivImpl γ hγ => ?_⟩
  have h3 : (3 : ℤ) ∣ ((M * 2 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K, by ring⟩ (dvd_mul_of_dvd_left hdivImpl 2))
  obtain ⟨γ', hγ', hcong, heq⟩ := hC M hM (dvd_trans ⟨3, rfl⟩ hdivImpl) τ₀ (matrixInProof_64 γ τ₀) isSymmInProof_32
    (dvdTrans_4 g γ τ₀ hγ.1 isSymmInProof_32).2 (hγ.2 τ₀ isSymmInProof_32)
  let G : symplecticGroup (Fin g) ℤ := ⟨γ', hγ'⟩
  have hSymplecticGroupMatrix : ((G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
      γ' = 1 := congrArg Subtype.val (inv_mul_cancel G)
  have hSymplecticGroup_3 : γ' * ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel G)
  set δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
  have hδ : δ ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hfix : matrixInProof_64 (δ * γ) τ₀ = τ₀ := by
    rw [(hmul g δ γ τ₀ hδ hγ.1 isSymmInProof_32).1, heq, ← (hmul g δ γ' τ₀ hδ hγ' isSymmInProof_32).1, hSymplecticGroupMatrix, honeImpl]
  have aevalInProof_90 : γ = γ' * (δ * γ) := by rw [← mul_assoc, hSymplecticGroup_3, one_mul]
  rcases transcendentalAlgebraMap_9 (δ * γ) (Submonoid.mul_mem _ hδ hγ.1) hfix with h | h
  · left
    rw [aevalInProof_90, h, mul_one]
    exact fun i j => dvd_trans h3 (hcong i j)
  · right
    rw [aevalInProof_90, h, mul_neg, mul_one, neg_neg]
    exact fun i j => dvd_trans h3 (hcong i j)

end Arithmetic.AbelianHeights
