module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex
open scoped MatrixOrder

private lemma normLeSum_12 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L V R : Matrix ι ι ℂ) (hV : V ∈ unitaryGroup ι ℂ) (i j : ι) :
    ‖(L * V * R) i j‖ ≤ ∑ b, ∑ a, ‖L i a‖ * ‖R b j‖ := by
  rw [mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, mul_apply]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary hV a b)) (norm_nonneg _)

private lemma powEqOne_61 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Matrix ι ι ℤ) (hγ : IsUnit γ) (C : ι → ι → ℝ)
    (hC : ∀ k i j, |(((γ ^ k) i j : ℤ) : ℝ)| ≤ C i j) :
    ∃ k : ℕ, 0 < k ∧ γ ^ k = 1 := by
  have hmem : ∀ k i j, (γ ^ k) i j ∈ Finset.Icc (-⌈C i j⌉) ⌈C i j⌉ := by
    intro k i j
    have h1 : (((|(γ ^ k) i j| : ℤ)) : ℝ) ≤ (⌈C i j⌉ : ℝ) := by
      push_cast
      exact (hC k i j).trans (Int.le_ceil _)
    have h2 : |(γ ^ k) i j| ≤ ⌈C i j⌉ := by exact_mod_cast h1
    rw [Finset.mem_Icc]
    exact abs_le.mp h2
  let f : ℕ → (i j : ι) → Finset.Icc (-⌈C i j⌉) ⌈C i j⌉ := fun k i j => ⟨(γ ^ k) i j, hmem k i j⟩
  have hpowImpl : ∀ {a b : ℕ}, f a = f b → a < b → ∃ k : ℕ, 0 < k ∧ γ ^ k = 1 := by
    intro a b hab hlt
    have heq : γ ^ a = γ ^ b := by
      ext i j
      exact congrArg Subtype.val (congrFun (congrFun hab i) j)
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    apply (hγ.pow a).mul_left_cancel
    rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, heq]
  obtain ⟨a, b, hNeInProof, hab⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hNeInProof with h | h
  · exact hpowImpl hab h
  · exact hpowImpl hab.symm h

variable {g : ℕ}

private lemma isUnitMatrix_18 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (hfix : matrixInProof_64 γ τ = τ) :
    IsUnit (matrixInProof_87 γ τ).det := by
  by_contra h
  rcases isEmpty_or_nonempty (Fin g) with hg | ⟨⟨i⟩⟩
  · exact h (by rw [det_isEmpty]; exact isUnit_one)
  have h0 : τ = 0 := by
    rw [← hfix, matrixInProof_64, nonsing_inv_apply_not_isUnit _ h, Matrix.mul_zero]
  have hpos := hτ.2.diag_pos (i := i)
  simp [h0] at hpos

private lemma toBlocksEqMatrix {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (hfix : matrixInProof_64 γ τ = τ) :
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      τ * matrixInProof_87 γ τ := by
  have hCastToBlocks : ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
      (matrixInProof_87 γ τ)⁻¹ = τ := hfix
  calc _ = ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
        (matrixInProof_87 γ τ)⁻¹ * matrixInProof_87 γ τ :=
        (nonsing_inv_mul_cancel_right _ _ (isUnitMatrix_18 hτ hfix)).symm
    _ = τ * matrixInProof_87 γ τ := by rw [hCastToBlocks]

private lemma fromBlocksEqToBlocks (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (Y Z : Matrix (Fin g) (Fin g) ℂ) :
    ((fromBlocks Y 0 0 Z)ᴴ * M * fromBlocks Y 0 0 Z).toBlocks₁₁ = Yᴴ * M.toBlocks₁₁ * Y := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  simp [fromBlocks_conjTranspose, fromBlocks_multiply]

private lemma fromBlocksEqSub (τ σ : Matrix (Fin g) (Fin g) ℂ) :
    ((fromBlocks τ σ 1 1)ᴴ * J (Fin g) ℂ * fromBlocks τ σ 1 1).toBlocks₁₁ = τ - τᴴ := by
  simp [J, fromBlocks_conjTranspose, fromBlocks_multiply]
  abel


private lemma fromBlocksIdentity_27 (Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (hΓ : Γ.map (starRingEnd ℂ) = Γ) (τ Y : Matrix (Fin g) (Fin g) ℂ)
    (h1 : Γ.toBlocks₁₁ * τ + Γ.toBlocks₁₂ = τ * Y) (h2 : Γ.toBlocks₂₁ * τ + Γ.toBlocks₂₂ = Y) :
    Γ * fromBlocks τ (τ.map (starRingEnd ℂ)) 1 1 =
      fromBlocks τ (τ.map (starRingEnd ℂ)) 1 1 *
        fromBlocks Y 0 0 (Y.map (starRingEnd ℂ)) := by
  have hA : Γ.toBlocks₁₁.map (starRingEnd ℂ) = Γ.toBlocks₁₁ := congrArg toBlocks₁₁ hΓ
  have hB : Γ.toBlocks₁₂.map (starRingEnd ℂ) = Γ.toBlocks₁₂ := congrArg toBlocks₁₂ hΓ
  have hC : Γ.toBlocks₂₁.map (starRingEnd ℂ) = Γ.toBlocks₂₁ := congrArg toBlocks₂₁ hΓ
  have hD : Γ.toBlocks₂₂.map (starRingEnd ℂ) = Γ.toBlocks₂₂ := congrArg toBlocks₂₂ hΓ
  have h1Impl := congrArg (starRingEnd ℂ).mapMatrix h1
  have h2' := congrArg (starRingEnd ℂ).mapMatrix h2
  simp only [map_add, map_mul, RingHom.mapMatrix_apply, hA, hB] at h1Impl
  simp only [map_add, RingHom.mapMatrix_apply, map_mul, hC, hD] at h2'
  conv_lhs => rw [← fromBlocks_toBlocks Γ]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
  rw [h1, h2, h1Impl, h2']

theorem matrixCast_3 : MatrixSymplecticGroupCondition_10 := by
  intro g γ τ hγ hτ hfix
  set Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := γ.map (Int.cast : ℤ → ℂ) with antidiagonalTupleInProof_8
  set Y := matrixInProof_87 γ τ with hAlgebraMapEqAeval
  have hYLePow : IsUnit Y.det := isUnitMatrix_18 hτ hfix
  have hStarRingEndIdentity_9 : Γ.map (starRingEnd ℂ) = Γ := by
    ext i j
    simp [antidiagonalTupleInProof_8]
  have hAddSubgroupIdentity_2 : Γᴴ = Γᵀ := by
    ext i j
    simp [antidiagonalTupleInProof_8, conjTranspose_apply]
  have hMem_48 : Γᵀ * J (Fin g) ℂ * Γ = J (Fin g) ℂ := by
    have := SymplecticGroup.mem_iff'.mp (SymplecticGroup.map_mem hγ (Int.castRingHom ℂ))
    simpa [antidiagonalTupleInProof_8] using this
  set Q : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks τ (τ.map (starRingEnd ℂ)) 1 1
    with hQEqAdd
  set TrdegOverCondition : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks Y 0 0 (Y.map (starRingEnd ℂ))
    with toBlocksInProof_5
  have hQ : Γ * Q = Q * TrdegOverCondition :=
    fromBlocksIdentity_27 Γ hStarRingEndIdentity_9 τ Y (toBlocksEqMatrix hτ hfix) rfl
  have hM : Qᴴ * J (Fin g) ℂ * Q = TrdegOverConditionᴴ * (Qᴴ * J (Fin g) ℂ * Q) * TrdegOverCondition := by
    calc Qᴴ * J (Fin g) ℂ * Q = Qᴴ * (Γᵀ * J (Fin g) ℂ * Γ) * Q := by rw [hMem_48]
      _ = (Γ * Q)ᴴ * J (Fin g) ℂ * (Γ * Q) := by
        rw [conjTranspose_mul, hAddSubgroupIdentity_2]; simp only [Matrix.mul_assoc]
      _ = TrdegOverConditionᴴ * (Qᴴ * J (Fin g) ℂ * Q) * TrdegOverCondition := by
        rw [hQ, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hY : Yᴴ * (τ - τᴴ) * Y = τ - τᴴ := by
    have := congrArg toBlocks₁₁ hM
    rw [fromBlocksEqToBlocks, fromBlocksEqSub] at this
    exact this.symm
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hτ.2.posSemidef.nonneg
  set B : Matrix (Fin g) (Fin g) ℂ := R.map ((↑) : ℝ → ℂ) with hBdefImpl
  have hsym : ∀ i j, τ j i = τ i j := fun i j => by simpa using congrFun₂ hτ.1 i j
  have hArithmeticActionIff : τᴴ = τ.map (starRingEnd ℂ) := by
    ext i j
    simp [conjTranspose_apply, hsym]
  have hT : τ - τᴴ = (2 * I) • (Bᴴ * B) := by
    ext i j
    have hij := congrFun₂ hR i j
    simp only [Matrix.map_apply, star_eq_conjTranspose, mul_apply, conjTranspose_apply,
      star_trivial] at hij
    simp only [Matrix.sub_apply, conjTranspose_apply, hsym, Matrix.smul_apply, mul_apply, hBdefImpl,
      Matrix.map_apply, smul_eq_mul, RCLike.star_def, Complex.sub_conj, hij]
    push_cast
    simp only [Complex.conj_ofReal]
    ring
  have hIsUnitIdentity_11 : R.det ≠ 0 := by
    have hpos := hτ.2.det_pos
    rw [hR, det_mul, star_eq_conjTranspose, det_conjTranspose, star_trivial] at hpos
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hBd : B.det = (R.det : ℂ) := by rw [hBdefImpl]; exact (Complex.ofRealHom.map_det R).symm
  have hMatrixIdentity_12 : B.det ≠ 0 := by rw [hBd]; exact_mod_cast hIsUnitIdentity_11
  have hBuImpl : IsUnit B.det := isUnit_iff_ne_zero.mpr hMatrixIdentity_12
  have hIsUnitEqBy_22 : IsUnit Bᴴ.det := by
    rw [det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hMatrixIdentity_12)
  have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hSubmoduleDepMembership : Yᴴ * (Bᴴ * B) * Y = Bᴴ * B := by
    rw [hT, Matrix.mul_smul, Matrix.smul_mul] at hY
    exact smul_right_injective _ hI hY
  set U := B * Y * B⁻¹ with hUdef
  have hAddGt : Uᴴ * U = 1 := by
    have e : Uᴴ * U = (Bᴴ)⁻¹ * (Yᴴ * (Bᴴ * B) * Y * B⁻¹) := by
      simp only [hUdef, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]
    rw [e, hSubmoduleDepMembership, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hIsUnitEqBy_22, mul_nonsing_inv _ hBuImpl]
  set V : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks U 0 0 (U.map (starRingEnd ℂ))
    with hVdef
  have hV : V ∈ unitaryGroup (Fin g ⊕ Fin g) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hUc : (U.map (starRingEnd ℂ))ᴴ * U.map (starRingEnd ℂ) = 1 := by
      have : (U.map (starRingEnd ℂ))ᴴ = Uᴴ.map (starRingEnd ℂ) := by
        ext i j
        simp [conjTranspose_apply]
      rw [this, ← Matrix.map_mul, hAddGt]
      simp
    rw [hVdef, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [hAddGt, hUc]
  set E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks B 0 0 (B.map (starRingEnd ℂ))
    with hBallIdentity_2
  have hPolynomialIdentity_2 : U * B = B * Y := by rw [hUdef, nonsing_inv_mul_cancel_right _ _ hBuImpl]
  have hWittVectorGt : E * TrdegOverCondition = V * E := by
    have hStarRingEndIdentity_2 := congrArg (starRingEnd ℂ).mapMatrix hPolynomialIdentity_2
    simp only [map_mul, RingHom.mapMatrix_apply] at hStarRingEndIdentity_2
    rw [hBallIdentity_2, toBlocksInProof_5, hVdef, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hPolynomialIdentity_2, hStarRingEndIdentity_2]
  have hAevalEqZero_3 : IsUnit Q.det := by
    rw [hQEqAdd, det_fromBlocks_one₂₂, Matrix.mul_one, ← hArithmeticActionIff, hT, det_smul, det_mul,
      det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero _ hI) (mul_ne_zero (star_ne_zero.mpr hMatrixIdentity_12) hMatrixIdentity_12))
  have squarefreeInProof_10 : IsUnit E.det := by
    rw [hBallIdentity_2, det_fromBlocks_zero₂₁]
    have : (B.map (starRingEnd ℂ)).det = starRingEnd ℂ B.det := ((starRingEnd ℂ).map_det B).symm
    rw [this]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hMatrixIdentity_12 ((map_ne_zero _).mpr hMatrixIdentity_12))
  have hpowImpl : ∀ k : ℕ, Γ ^ k = Q * E⁻¹ * V ^ k * (E * Q⁻¹) := by
    intro k
    have h1 : Q * TrdegOverCondition ^ k = Γ ^ k * Q :=
      SemiconjBy.pow_right (show SemiconjBy Q TrdegOverCondition Γ from hQ.symm) k
    have h2 : E * TrdegOverCondition ^ k = V ^ k * E := SemiconjBy.pow_right (show SemiconjBy E TrdegOverCondition V from hWittVectorGt) k
    have h3 : TrdegOverCondition ^ k = E⁻¹ * (V ^ k * E) := by rw [← h2, nonsing_inv_mul_cancel_left _ _ squarefreeInProof_10]
    calc Γ ^ k = Γ ^ k * Q * Q⁻¹ := (mul_nonsing_inv_cancel_right _ _ hAevalEqZero_3).symm
      _ = Q * TrdegOverCondition ^ k * Q⁻¹ := by rw [h1]
      _ = Q * E⁻¹ * V ^ k * (E * Q⁻¹) := by rw [h3]; simp only [Matrix.mul_assoc]
  have hValueNonpos_2 : IsUnit γ := (isUnit_iff_isUnit_det γ).mpr (SymplecticGroup.symplectic_det hγ)
  refine powEqOne_61 γ hValueNonpos_2
    (fun i j => ∑ b, ∑ a, ‖(Q * E⁻¹) i a‖ * ‖(E * Q⁻¹) b j‖) fun k i j => ?_
  have hk : (γ ^ k).map (Int.cast : ℤ → ℂ) = Γ ^ k := by
    simpa [antidiagonalTupleInProof_8] using map_pow (Int.castRingHom ℂ).mapMatrix γ k
  have := normLeSum_12 (Q * E⁻¹) (V ^ k) (E * Q⁻¹) (pow_mem hV k) i j
  rw [← hpowImpl k, ← hk, Matrix.map_apply, Complex.norm_intCast] at this
  exact this

end Arithmetic.AbelianHeights

