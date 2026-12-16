import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex

variable {g : ℕ}

private abbrev matrixInProof_510 (τ : Pt g) : Matrix (Fin g) (Fin g) ℝ := τ.map re
private abbrev matrixInProof_754 (τ : Pt g) : Matrix (Fin g) (Fin g) ℝ := τ.map im

private lemma matrixIdentity_689 (τ : Pt g) : ofRealIdentity τ = fromBlocks (matrixInProof_510 τ * (matrixInProof_754 τ)⁻¹)
    (-(matrixInProof_754 τ + matrixInProof_510 τ * (matrixInProof_754 τ)⁻¹ * matrixInProof_510 τ)) (matrixInProof_754 τ)⁻¹
    (-((matrixInProof_754 τ)⁻¹ * matrixInProof_510 τ)) := rfl

private lemma isUnitMatrix_20 {τ : Pt g} (h : τ ∈ pNeEval g) : IsUnit (matrixInProof_754 τ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit

private lemma matrixIsSymm_11 {τ : Pt g} (h : τ.IsSymm) : (matrixInProof_510 τ).IsSymm ∧ (matrixInProof_754 τ).IsSymm :=
  ⟨h.map _, h.map _⟩

private lemma mulIdentity_1481 {τ : Pt g} (h : τ ∈ pNeEval g) : ofRealIdentity τ * ofRealIdentity τ = -1 := by
  have hu := isUnitMatrix_20 h
  have h1 : matrixInProof_754 τ * (matrixInProof_754 τ)⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : (matrixInProof_754 τ)⁻¹ * matrixInProof_754 τ = 1 := nonsing_inv_mul _ hu
  have h1Impl (M : Matrix (Fin g) (Fin g) ℝ) : matrixInProof_754 τ * ((matrixInProof_754 τ)⁻¹ * M) = M := by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h2' (M : Matrix (Fin g) (Fin g) ℝ) : (matrixInProof_754 τ)⁻¹ * (matrixInProof_754 τ * M) = M := by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [matrixIdentity_689, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, neg_zero]
  congr 1
  · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, h1]
    abel
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      h1Impl, h2, Matrix.mul_one, neg_neg]
    abel
  · simp only [Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h2, neg_neg]
    abel

private lemma matrixTransposeNonsingInv {τ : Pt g} (h : τ ∈ pNeEval g) : SubringIsHomogeneousOneData (ofRealIdentity τ) := by
  obtain ⟨hx, hy⟩ := matrixIsSymm_11 h.1
  have hw : ((matrixInProof_754 τ)⁻¹)ᵀ = (matrixInProof_754 τ)⁻¹ := by rw [transpose_nonsing_inv, hy.eq]
  rw [SubringIsHomogeneousOneData, matrixIdentity_689, fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add, ← fromBlocks_zero]
  simp only [transpose_mul, transpose_add, transpose_neg, hw, hx.eq, hy.eq, Matrix.mul_assoc,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul]
  congr 1 <;> abel

private lemma matrixEqFromBlocks {τ : Pt g} (h : τ ∈ pNeEval g) : matrixInProof_17 τ =
    (fromBlocks 1 (-matrixInProof_510 τ) 0 1)ᵀ * fromBlocks (matrixInProof_754 τ)⁻¹ 0 0 (matrixInProof_754 τ) *
      fromBlocks 1 (-matrixInProof_510 τ) 0 1 := by
  obtain ⟨hx, -⟩ := matrixIsSymm_11 h.1
  rw [matrixInProof_17, matrixIdentity_689, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_neg]
  simp only [transpose_one, transpose_zero, transpose_neg, hx.eq, Matrix.mul_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, neg_neg, neg_zero]
  congr 1
  abel

private lemma fromBlocksPosDef_5 {m n : Type} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.fromBlocks (by simp) hD.1, fun v hvImpl => ?_⟩
  have hv' : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra! hc
    exact hvImpl (funext fun i => by
      cases i with
      | inl i => exact congrFun hc.1 i
      | inr i => exact congrFun hc.2 i)
  have key : star v ⬝ᵥ (fromBlocks A 0 0 D) *ᵥ v =
      star (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) + star (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
    rw [fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [key]
  rcases hv' with hv' | hv'
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hv')
      (hD.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hD.dotProduct_mulVec_pos hv')

private lemma matrixPosDef_15 {τ : Pt g} (h : τ ∈ pNeEval g) : (matrixInProof_17 τ).PosDef := by
  have hP : IsUnit (fromBlocks (1 : Matrix (Fin g) (Fin g) ℝ) (-matrixInProof_510 τ) 0
      (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact isUnit_one
  rw [matrixEqFromBlocks h, ← conjTranspose_eq_transpose_of_trivial]
  exact (fromBlocksPosDef_5 h.2.inv h.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hP)

private lemma matrixEqOne_102 {τ : Pt g} (h : τ ∈ pNeEval g) : (matrixInProof_17 τ).det = 1 := by
  rw [matrixEqFromBlocks h, det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_one, det_nonsing_inv_mul_det _ (isUnitMatrix_20 h), mul_one, one_mul, mul_one]

private lemma fromBlocksIff (τ : Pt g) (A : matrixSymplecticGroup g ℝ) :
    OfRealFromRowsCondition τ A ↔
      A * fromBlocks (matrixInProof_754 τ) (matrixInProof_510 τ) 0 1 = fromBlocks (matrixInProof_510 τ) (-matrixInProof_754 τ) 1 0 := by
  have hreImpl : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map re = A * M.map re :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.re_sum]
  have himImpl : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map im = A * M.map im :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.im_sum]
  have fIdentity : ∀ {k : Type} (M N : Matrix (Fin g ⊕ Fin g) k ℂ),
      M = N ↔ M.map re = N.map re ∧ M.map im = N.map im := fun M N => by
    refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
    ext i j
    exact Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
  have hFromRowsIdentity : (fromRows τ (1 : Pt g)).map re = fromRows (matrixInProof_510 τ) 1 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have hFromRowsIdentity_3 : (fromRows τ (1 : Pt g)).map im = fromRows (matrixInProof_754 τ) 0 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have hK : fromBlocks (matrixInProof_754 τ) (matrixInProof_510 τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (matrixInProof_754 τ) 0) (fromRows (matrixInProof_510 τ) 1) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  have hR : fromBlocks (matrixInProof_510 τ) (-matrixInProof_754 τ) 1 (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (matrixInProof_510 τ) 1) (-fromRows (matrixInProof_754 τ) 0) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  have hFromRowsIdentity_2 : (I • fromRows τ (1 : Pt g)).map re = -(fromRows τ (1 : Pt g)).map im := by
    ext i j; simp
  have hIim : (I • fromRows τ (1 : Pt g)).map im = (fromRows τ (1 : Pt g)).map re := by
    ext i j; simp
  rw [OfRealFromRowsCondition, fIdentity, hreImpl, himImpl, hFromRowsIdentity_2, hIim, hFromRowsIdentity, hFromRowsIdentity_3, hK, hR, mul_fromCols, fromCols_inj.eq_iff]
  exact and_comm

private lemma fromBlocksIdentity_29 {τ : Pt g} (h : τ ∈ pNeEval g) :
    ofRealIdentity τ * fromBlocks (matrixInProof_754 τ) (matrixInProof_510 τ) 0 1 =
      fromBlocks (matrixInProof_510 τ) (-matrixInProof_754 τ) 1 0 := by
  have h2 : (matrixInProof_754 τ)⁻¹ * matrixInProof_754 τ = 1 := nonsing_inv_mul _ (isUnitMatrix_20 h)
  rw [matrixIdentity_689, fromBlocks_multiply]
  simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.mul_zero, add_zero, h2]
  congr 1 <;> abel

private lemma iffIsUnitFromBlocks {τ : Pt g} (h : τ ∈ pNeEval g) (A : matrixSymplecticGroup g ℝ) : OfRealFromRowsCondition τ A ↔ A = ofRealIdentity τ := by
  have hK : IsUnit (fromBlocks (matrixInProof_754 τ) (matrixInProof_510 τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact isUnitMatrix_20 h
  rw [fromBlocksIff, ← fromBlocksIdentity_29 h]
  exact ⟨fun hA => hK.mul_left_injective hA, fun hA => hA ▸ rfl⟩

private lemma injOnInProof_5 : Set.InjOn ofRealIdentity (pNeEval g) := by
  intro τ₁ h₁ τ₂ h₂ he
  rw [matrixIdentity_689, matrixIdentity_689, fromBlocks_inj] at he
  obtain ⟨hA, -, hC, -⟩ := he
  have himImpl : matrixInProof_754 τ₁ = matrixInProof_754 τ₂ := by
    rw [← nonsing_inv_nonsing_inv _ (isUnitMatrix_20 h₁), hC,
      nonsing_inv_nonsing_inv _ (isUnitMatrix_20 h₂)]
  have hreImpl : matrixInProof_510 τ₁ = matrixInProof_510 τ₂ := by
    have e1 : matrixInProof_510 τ₁ = matrixInProof_510 τ₁ * (matrixInProof_754 τ₁)⁻¹ * matrixInProof_754 τ₁ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnitMatrix_20 h₁), Matrix.mul_one]
    have e2 : matrixInProof_510 τ₂ = matrixInProof_510 τ₂ * (matrixInProof_754 τ₂)⁻¹ * matrixInProof_754 τ₂ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnitMatrix_20 h₂), Matrix.mul_one]
    rw [e1, e2, hA, himImpl]
  ext i j
  exact Complex.ext (congrFun (congrFun hreImpl i) j) (congrFun (congrFun himImpl i) j)

private lemma continuousOnInProof_13 : ContinuousOn ofRealIdentity (pNeEval g) := by
  have hreImpl : Continuous (matrixInProof_510 : Pt g → _) := continuous_id.matrix_map continuous_re
  have himImpl : Continuous (matrixInProof_754 : Pt g → _) := continuous_id.matrix_map continuous_im
  have hinv : ContinuousOn (fun τ : Pt g => (matrixInProof_754 τ)⁻¹) (pNeEval g) := by
    have hdetImpl : ContinuousOn (fun τ : Pt g => ((matrixInProof_754 τ).det)⁻¹) (pNeEval g) :=
      (himImpl.matrix_det.continuousOn).inv₀ fun τ h => (isUnitMatrix_20 h).ne_zero
    have := hdetImpl.smul (himImpl.matrix_adjugate.continuousOn)
    refine this.congr fun τ _ => ?_
    show (τ.map im)⁻¹ = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [continuousOn_iff_continuous_domRestrict] at hinv ⊢
  have hByIdentity_7 : Continuous ((pNeEval g).domRestrict (matrixInProof_510 : Pt g → _)) :=
    hreImpl.comp continuous_subtype_val
  have hOneBound_46 : Continuous ((pNeEval g).domRestrict (matrixInProof_754 : Pt g → _)) :=
    himImpl.comp continuous_subtype_val
  show Continuous fun τ : pNeEval g => fromBlocks (matrixInProof_510 τ.1 * (matrixInProof_754 τ.1)⁻¹)
    (-(matrixInProof_754 τ.1 + matrixInProof_510 τ.1 * (matrixInProof_754 τ.1)⁻¹ * matrixInProof_510 τ.1)) (matrixInProof_754 τ.1)⁻¹
    (-((matrixInProof_754 τ.1)⁻¹ * matrixInProof_510 τ.1))
  exact Continuous.matrix_fromBlocks (hByIdentity_7.matrix_mul hinv)
    ((hOneBound_46.add ((hByIdentity_7.matrix_mul hinv).matrix_mul hByIdentity_7)).neg) hinv (hinv.matrix_mul hByIdentity_7).neg

private lemma isSymmOneSmul : (pNeEval g).Nonempty := by
  refine ⟨I • (1 : Pt g), (isSymm_one (α := ℂ)).smul I, ?_⟩
  have : (I • (1 : Pt g)).map im = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [this]
  exact PosDef.one

theorem coefficientNormInProof_2 : coefficientNormImpl := fun _ =>
  ⟨fun _ h => ⟨mulIdentity_1481 h, matrixTransposeNonsingInv h, matrixPosDef_15 h, matrixEqOne_102 h, iffIsUnitFromBlocks h⟩,
    injOnInProof_5, continuousOnInProof_13, isSymmOneSmul⟩

end SiegelModularVarieties
