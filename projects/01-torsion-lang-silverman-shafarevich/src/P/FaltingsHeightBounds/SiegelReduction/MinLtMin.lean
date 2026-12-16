module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex ComplexConjugate

variable {g : ℕ}

private lemma toBlocksIdentity_3 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = 0 ∧
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ = -1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₁ = 1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = 0 := by
  have h := SymplecticGroup.mem_iff'.mp hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.mp h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]; simpa using h1
  · rw [sub_eq_add_neg]; simpa using h2
  · rw [sub_eq_add_neg]; simpa using h3
  · rw [sub_eq_add_neg]; simpa using h4

private abbrev matrixInProof_690 (P : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  P.map (Int.cast : ℤ → ℂ)

private lemma matrixIdentity_600 (P Q : Matrix (Fin g) (Fin g) ℤ) :
    matrixInProof_690 (P * Q) = matrixInProof_690 P * matrixInProof_690 Q := by
  ext i j; simp [Matrix.mul_apply]

private lemma matrixIdentity_716 {P Q R S Z : Matrix (Fin g) (Fin g) ℤ}
    (h : Pᵀ * Q - Rᵀ * S = Z) : (matrixInProof_690 P)ᵀ * matrixInProof_690 Q - (matrixInProof_690 R)ᵀ * matrixInProof_690 S = matrixInProof_690 Z := by
  subst h; ext i j; simp [Matrix.mul_apply]

private lemma matrixIdentity_605 (P : Matrix (Fin g) (Fin g) ℤ) :
    (matrixInProof_690 P)ᴴ = (matrixInProof_690 P)ᵀ := by
  ext i j; simp [conjTranspose_apply]

private lemma subEqOfReal {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    X - Xᴴ = (2 * I) • (X.map Complex.im).map (Complex.ofReal) := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, hX.apply, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  rw [Complex.star_def, Complex.sub_conj]
  push_cast; ring

private lemma matrixEqDet_21 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : IsUnit (matrixInProof_79 γ τ).det) (hW : (matrixInProof_70 γ τ).IsSymm) :
    ((matrixInProof_70 γ τ).map Complex.im).det *
      Complex.normSq (matrixInProof_79 γ τ).det = (τ.map Complex.im).det := by
  obtain ⟨r1, r2, addBound, zMod_4⟩ := toBlocksIdentity_3 hγ
  have c1 := matrixIdentity_716 r1
  have c2 := matrixIdentity_716 r2
  have c3Impl := matrixIdentity_716 addBound
  have ofNatCond := matrixIdentity_716 zMod_4
  set M := matrixInProof_79 γ τ with hMdefImpl
  set N := matrixInProof_98 γ τ with hXIdentity_2
  set W := matrixInProof_70 γ τ with hWdef
  have extInProof_27 : W * M = N := by
    rw [hWdef, matrixInProof_70, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]
  have hMN : Mᴴ * N - Nᴴ * M = τ - τᴴ := by
    have e1 : Mᴴ = τᴴ * (matrixInProof_690 γ.toBlocks₂₁)ᵀ + (matrixInProof_690 γ.toBlocks₂₂)ᵀ := by
      rw [hMdefImpl, matrixInProof_79, conjTranspose_add, conjTranspose_mul,
        matrixIdentity_605, matrixIdentity_605]
    have e2 : Nᴴ = τᴴ * (matrixInProof_690 γ.toBlocks₁₁)ᵀ + (matrixInProof_690 γ.toBlocks₁₂)ᵀ := by
      rw [hXIdentity_2, matrixInProof_98, conjTranspose_add, conjTranspose_mul,
        matrixIdentity_605, matrixIdentity_605]
    have e3Impl : Mᴴ * N - Nᴴ * M =
        τᴴ * ((matrixInProof_690 γ.toBlocks₂₁)ᵀ * matrixInProof_690 γ.toBlocks₁₁ -
          (matrixInProof_690 γ.toBlocks₁₁)ᵀ * matrixInProof_690 γ.toBlocks₂₁) * τ +
        τᴴ * ((matrixInProof_690 γ.toBlocks₂₁)ᵀ * matrixInProof_690 γ.toBlocks₁₂ -
          (matrixInProof_690 γ.toBlocks₁₁)ᵀ * matrixInProof_690 γ.toBlocks₂₂) +
        ((matrixInProof_690 γ.toBlocks₂₂)ᵀ * matrixInProof_690 γ.toBlocks₁₁ -
          (matrixInProof_690 γ.toBlocks₁₂)ᵀ * matrixInProof_690 γ.toBlocks₂₁) * τ +
        ((matrixInProof_690 γ.toBlocks₂₂)ᵀ * matrixInProof_690 γ.toBlocks₁₂ -
          (matrixInProof_690 γ.toBlocks₁₂)ᵀ * matrixInProof_690 γ.toBlocks₂₂) := by
      rw [e1, e2, hMdefImpl, hXIdentity_2, matrixInProof_79, matrixInProof_98]
      noncomm_ring
    rw [e3Impl, c1, c2, c3Impl, ofNatCond]
    have z : matrixInProof_690 (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
    have o : matrixInProof_690 (1 : Matrix (Fin g) (Fin g) ℤ) = 1 := by ext i j; simp [one_apply]
    have n : matrixInProof_690 (-1 : Matrix (Fin g) (Fin g) ℤ) = -1 := by ext i j; simp [one_apply]
    rw [z, o, n]
    noncomm_ring
  have key : Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M =
      (τ.map Complex.im).map Complex.ofReal := by
    have hMulNeMulNeZero : (2 * I : ℂ) ≠ 0 := by simp
    have : (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M) =
        (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := by
      calc (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M)
          = Mᴴ * ((2 * I) • (W.map Complex.im).map Complex.ofReal) * M := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = Mᴴ * (W - Wᴴ) * M := by rw [subEqOfReal hW]
        _ = Mᴴ * N - Nᴴ * M := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Mᴴ W, extInProof_27,
              ← conjTranspose_mul, extInProof_27]
        _ = τ - τᴴ := hMN
        _ = (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := subEqOfReal hτ
    exact smul_right_injective _ hMulNeMulNeZero this
  have hdetImpl := congrArg Matrix.det key
  rw [det_mul, det_mul, det_conjTranspose] at hdetImpl
  have hOfRealEqDet : ((W.map Complex.im).map Complex.ofReal).det = ((W.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  have hOfRealEqDet_2 : ((τ.map Complex.im).map Complex.ofReal).det = ((τ.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [hOfRealEqDet, hOfRealEqDet_2] at hdetImpl
  apply Complex.ofReal_injective
  push_cast
  rw [← hdetImpl, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

private def matrixInProof_645 (U V S : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ (S * V) 0 V

private lemma matrixMemSymplecticGroup_6 {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (hS : Sᵀ = S) : matrixInProof_645 U V S ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, matrixInProof_645, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  have h1 : (V * U)ᵀ = 1 := by rw [hVU, transpose_one]
  rw [transpose_mul] at h1
  congr 1
  · simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
      Matrix.neg_mul, transpose_mul, hS]
    rw [transpose_transpose, Matrix.mul_assoc, hVU, Matrix.mul_one, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
    simp
  · simp [h1]
  · simp [hVU]
  · simp

private lemma matrixIdentity_666 {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_70 (matrixInProof_645 U V S) τ = matrixInProof_690 Uᵀ * τ * matrixInProof_690 U + matrixInProof_690 S := by
  have hUV : U * V = 1 := mul_eq_one_comm.mp hVU
  have hinv : (matrixInProof_690 V)⁻¹ = matrixInProof_690 U := by
    apply Matrix.inv_eq_left_inv
    rw [← matrixIdentity_600, hUV]; ext i j; simp [one_apply]
  have hVU' : matrixInProof_690 V * matrixInProof_690 U = 1 := by
    rw [← matrixIdentity_600, hVU]; ext i j; simp [one_apply]
  have h0 : matrixInProof_690 (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
  simp only [matrixInProof_70, matrixInProof_98, matrixInProof_79, matrixInProof_645,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  change (matrixInProof_690 Uᵀ * τ + matrixInProof_690 (S * V)) * (matrixInProof_690 0 * τ + matrixInProof_690 V)⁻¹ = _
  rw [h0, Matrix.zero_mul, zero_add, hinv, Matrix.add_mul, matrixIdentity_600, Matrix.mul_assoc (matrixInProof_690 S),
    hVU', Matrix.mul_one]

private def matrixInProof_629 (k : Fin g) (a b : ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  diagonal fun i => if i = k then a else b

private def matrixInProof_547 (k : Fin g) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks (matrixInProof_629 k 0 1) (matrixInProof_629 k (-1) 0) (matrixInProof_629 k 1 0) (matrixInProof_629 k 0 1)

private lemma matrixMemSymplecticGroup_5 (k : Fin g) :
    matrixInProof_547 k ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, matrixInProof_547, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [matrixInProof_629, diagonal_transpose, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
    zero_add, add_zero, Matrix.neg_mul, diagonal_mul_diagonal]
  congr 1 <;> ext i j <;> simp [diagonal_apply, one_apply] <;> split_ifs <;> simp_all

private lemma matrixIdentity_626 (k : Fin g) (hk : k.val = 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixInProof_79 (matrixInProof_547 k) τ).det = τ k k := by
  have entry : ∀ i j, matrixInProof_79 (matrixInProof_547 k) τ i j =
      (if i = k then τ i j else 0) + (if i = j ∧ i ≠ k then 1 else 0) := by
    intro i j
    simp only [matrixInProof_79, matrixInProof_547, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, matrixInProof_629]
    by_cases hik : i = k <;> by_cases hij : i = j <;>
      simp [diagonal_apply, Matrix.add_apply, Matrix.diagonal_mul, hik, hij]
  rw [det_of_isUpperTriangular]
  · rw [Finset.prod_eq_single k]
    · simp [entry]
    · intro i _ hik; simp [entry, hik]
    · simp
  · intro i j hji
    rw [entry]
    have hik : i ≠ k := by
      rintro rfl
      simp only [id] at hji
      rw [Fin.lt_def, hk] at hji
      omega
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hji
    simp [hik, hij]

private lemma matrixCast_10 (P : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixInProof_690 Pᵀ * τ * matrixInProof_690 P).map Complex.im =
      (P.map (Int.cast : ℤ → ℝ))ᵀ * τ.map Complex.im * P.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private lemma hunitMatrixIdentityLe (toBlocksInProof_3 : MatrixSymplecticGroupCondition) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ)
    (hmax : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((matrixInProof_70 γ τ).map Complex.im).det ≤ (τ.map Complex.im).det)
    (k : Fin g) (hk : k.val = 0) (hreImpl : |(τ k k).re| ≤ 1 / 2) : 1 / 2 ≤ (τ k k).im := by
  have hσ := matrixMemSymplecticGroup_5 k
  obtain ⟨hunit, dvdTrans_4, -⟩ := toBlocksInProof_3 g _ hσ τ hτ
  have hidImpl := matrixEqDet_21 hσ hτ.1 hunit dvdTrans_4.1
  rw [matrixIdentity_626 k hk] at hidImpl
  have h1 := hmax _ hσ
  have hp1 : 0 < ((matrixInProof_70 (matrixInProof_547 k) τ).map Complex.im).det :=
    dvdTrans_4.2.det_pos
  have hns : 1 ≤ Complex.normSq (τ k k) := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h hp1]
  have hpos : 0 < (τ k k).im := hτ.2.diag_pos (i := k)
  rw [Complex.normSq_apply] at hns
  have hAbsReLeNormIdentity : (τ k k).re * (τ k k).re ≤ 1 / 4 := by
    have := abs_le.mp hreImpl
    nlinarith
  nlinarith

theorem minLtMin_2 : ArithmeticAbelianHeightsCondition_65 := by
  intro toBlocksInProof_3 matrixCondition_93 hMax g
  obtain ⟨countableMvPolynomial, hcM, hM⟩ := matrixCondition_93 g
  refine ⟨min countableMvPolynomial (1 / 2), lt_min hcM (by norm_num), fun τ hτ => ?_⟩
  obtain ⟨γ₀, linkInProof_2, hmax⟩ := hMax g τ hτ
  have hSiegelIdentity_3 : SiegelImpl (matrixInProof_70 γ₀ τ) := (toBlocksInProof_3 g γ₀ linkInProof_2 τ hτ).2.1
  obtain ⟨U, hU, hMatrix_32⟩ := hM ((matrixInProof_70 γ₀ τ).map Complex.im) hSiegelIdentity_3.2
  simp only at hMatrix_32
  obtain ⟨hMvPolynomialEqK, hoff, logbInProof_3⟩ := hMatrix_32
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  set τ₁ := matrixInProof_70 γ₀ τ with hτ₁
  set τ' := matrixInProof_690 Uᵀ * τ₁ * matrixInProof_690 U with hτ'
  have hToBlocks_4 : τ'ᵀ = τ' := by
    have e1 : (matrixInProof_690 U)ᵀ = matrixInProof_690 Uᵀ := by ext; simp
    have e2 : (matrixInProof_690 Uᵀ)ᵀ = matrixInProof_690 U := by ext; simp
    rw [hτ', transpose_mul, transpose_mul, hSiegelIdentity_3.1.eq, e1, e2, Matrix.mul_assoc]
  set S : Matrix (Fin g) (Fin g) ℤ := fun i j => -round ((τ' i j).re) with hSdef
  have hS : Sᵀ = S := by
    ext i j
    have := congrFun (congrFun hToBlocks_4 i) j
    simp only [transpose_apply] at this
    show -round (τ' j i).re = -round (τ' i j).re
    rw [this]
  have hSymplecticGroupMembership := matrixMemSymplecticGroup_6 hVU hS
  have hγ := mul_mem hSymplecticGroupMembership linkInProof_2
  refine ⟨_, hγ, ?_⟩
  have hcomp : matrixInProof_70 (matrixInProof_645 U U⁻¹ S * γ₀) τ = τ' + matrixInProof_690 S := by
    rw [(toBlocksInProof_3 g γ₀ linkInProof_2 τ hτ).2.2 _ hSymplecticGroupMembership, matrixIdentity_666 hVU]
  set τ₂ := matrixInProof_70 (matrixInProof_645 U U⁻¹ S * γ₀) τ with hτ₂
  have hSiegelIdentity_4 : SiegelImpl τ₂ := (toBlocksInProof_3 g _ hγ τ hτ).2.1
  have hY : τ₂.map Complex.im =
      (U.map (Int.cast : ℤ → ℝ))ᵀ * τ₁.map Complex.im * U.map (Int.cast : ℤ → ℝ) := by
    rw [hcomp, ← matrixCast_10 U τ₁]
    ext i j
    simp [hτ']
  have hdetImpl : (τ₂.map Complex.im).det = (τ₁.map Complex.im).det := by
    have hdU : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) U).symm
    rw [hY, det_mul, det_mul, det_transpose, hdU]
    rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
  have hSymplecticGroup : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((matrixInProof_70 γ τ₂).map Complex.im).det ≤ (τ₂.map Complex.im).det := by
    intro γ' hγ'
    rw [← (toBlocksInProof_3 g _ hγ τ hτ).2.2 γ' hγ', hdetImpl]
    exact hmax _ (mul_mem hγ' hγ)
  have hreImpl : ∀ i j, |(τ₂ i j).re| ≤ 1 / 2 := by
    intro i j
    rw [hcomp]
    have := abs_sub_round (τ' i j).re
    have e : matrixInProof_690 S i j = ((-round (τ' i j).re : ℤ) : ℂ) := rfl
    rw [Matrix.add_apply, e, Complex.add_re, Complex.intCast_re]
    push_cast
    simpa [sub_eq_add_neg] using this
  rw [← hY] at hMvPolynomialEqK hoff logbInProof_3
  simp only [Matrix.map_apply] at hMvPolynomialEqK hoff
  have hOneBound_24 : ∀ i : Fin g, 1 / 2 ≤ (τ₂ i i).im := by
    intro i
    have hk : (⟨0, i.pos⟩ : Fin g).val = 0 := rfl
    have := hunitMatrixIdentityLe toBlocksInProof_3 hSiegelIdentity_4 hSymplecticGroup ⟨0, i.pos⟩ hk (hreImpl _ _)
    exact this.trans (hMvPolynomialEqK _ _ (by rw [Fin.le_def]; exact Nat.zero_le _))
  have hsym : ∀ i j, (τ₂ j i).im = (τ₂ i j).im := fun i j => by rw [hSiegelIdentity_4.1.apply]
  have hc1 : min countableMvPolynomial (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  refine ⟨fun i => (min_le_right _ _).trans (hOneBound_24 i), fun i j => ?_, fun m => ?_, hreImpl⟩
  · have key : |(τ₂ i j).im| ≤ min (τ₂ i i).im (τ₂ j j).im := by
      rcases lt_trichotomy i j with h | h | h
      · have h1 := hoff i j h
        have h2 := hMvPolynomialEqK i j h.le
        have h3 := hOneBound_24 i
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
      · subst h
        rw [abs_of_pos (by linarith [hOneBound_24 i]), min_self]
      · have h1 := hoff j i h
        have h2 := hMvPolynomialEqK j i h.le
        have h3 := hOneBound_24 j
        rw [hsym] at h1
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans key
  · have hs : 0 ≤ ∑ i, (τ₂ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hOneBound_24 i]) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans (logbInProof_3 m)

end Arithmetic.AbelianHeights
