module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HVHcong
public import P.FaltingsHeightBounds.ThetaTransformationFormula.LamBound2
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ExpDual

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem siegelCast_2 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) : SiegelImpl (τ + B.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨hτ.1.add (hB.map _), ?_⟩
  have h : (τ + B.map (Int.cast : ℤ → ℂ)).map Complex.im = τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2

private theorem isUnitDet_22 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    IsUnit τ.det ∧ SiegelImpl (-τ⁻¹) := by
  obtain ⟨h1, h2, -⟩ :=
    castToBlocks_2 g (J (Fin g) ℤ) (SymplecticGroup.J_mem _ _) τ hτ
  have hd : matrixInProof_79 (J (Fin g) ℤ) τ = τ := by
    simp [matrixInProof_79, J]
  have hm : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  have ha : matrixInProof_70 (J (Fin g) ℤ) τ = -τ⁻¹ := by
    rw [matrixInProof_70, hd]
    simp [matrixInProof_98, J, hm]
  rw [hd] at h1
  rw [ha] at h2
  exact ⟨h1, h2⟩

private theorem invEqLeftInvNegMulNegEq_2 {A : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ :=
  inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h])

private theorem expIdentity_172 (τ : Matrix (Fin g) (Fin g) ℂ) :
    expInProof_26 τ 0 0 = expInProof_18 τ 0 0 0 := by
  unfold expInProof_26 expInProof_18
  congr 1
  ext n
  have h0 : (fun j => (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = 0 := by
    funext j
    simp
  have hvImpl : (fun j => (n j : ℂ) + (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = eqnInProof n + 0 := by
    funext j
    simp [eqnInProof]
  rw [h0, hvImpl]
  simp

private theorem addEqExp_16 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm)
    (hdetImpl : IsUnit ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det) :
    ∃ κ : ℂ, κ ^ 2 = ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
      expInProof_26 (τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) 0 0 = κ * expInProof_26 τ 0 0 := by
  set C : Matrix (Fin g) (Fin g) ℤ := 2 • B with hCdef
  have hC : C.IsSymm := hB.smul 2
  obtain ⟨hshift, -, -⟩ := addIdentity_356 g
  set Cc : Matrix (Fin g) (Fin g) ℂ := C.map (Int.cast : ℤ → ℂ) with hCc
  obtain ⟨hu, h₁⟩ := isUnitDet_22 hτ
  have h₂ := siegelCast_2 h₁ hC.neg
  have hcast : (-C).map (Int.cast : ℤ → ℂ) = -Cc := by
    ext i j
    simp [Cc]
  rw [hcast] at h₂
  have hfac : τ⁻¹ + Cc = (Cc * τ + 1) * τ⁻¹ := by
    rw [add_mul, one_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_comm]
  have hτ₂ : -τ⁻¹ + -Cc = -((Cc * τ + 1) * τ⁻¹) := by
    rw [← hfac, neg_add]
  have hP : IsUnit ((Cc * τ + 1) * τ⁻¹).det := by
    rw [det_mul]
    exact hdetImpl.mul (isUnit_nonsing_inv_det _ hu)
  have hτ₃ : -(-τ⁻¹ + -Cc)⁻¹ = τ * (Cc * τ + 1)⁻¹ := by
    rw [hτ₂, invEqLeftInvNegMulNegEq_2 hP, neg_neg, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu]
  obtain ⟨k₁, hk₁, hθ₁⟩ := arithmeticAbelianHeights_232 g τ hτ
  obtain ⟨k₂, hk₂, hStarTrivial⟩ := arithmeticAbelianHeights_232 g _ h₂
  refine ⟨k₁ * k₂, ?_, ?_⟩
  · have hd : τ.det * τ⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ hu, det_one]
    have hI : (-I) ^ Fintype.card (Fin g) * I ^ Fintype.card (Fin g) = 1 := by
      rw [← mul_pow]
      simp
    rw [mul_pow, hk₁, hk₂, hτ₂, smul_neg, neg_neg, ← neg_smul, det_smul, det_smul, det_mul]
    linear_combination (τ.det * τ⁻¹.det * (Cc * τ + 1).det) * hI + (Cc * τ + 1).det * hd
  · have ht := unfoldExp g _ h₁ (-C) hC.neg 0 0
    rw [hcast] at ht
    have hk : ((0 : Fin g → ℝ) + (-C).map (Int.cast : ℤ → ℝ) *ᵥ (0 : Fin g → ℝ) +
        fun j => (((-C) j j : ℤ) : ℝ) / 2) = 0 + fun j => (((-B j j : ℤ)) : ℝ) := by
      funext j
      simp only [Pi.add_apply, Pi.zero_apply, mulVec_zero, zero_add, add_zero, C,
        Matrix.neg_apply, Matrix.smul_apply, Int.cast_neg]
      rw [two_nsmul]
      push_cast
      ring
    have hs := (hshift (-τ⁻¹) 0 0 fun j => -B j j).2
    rw [← hτ₃, hStarTrivial, neg_zero, ht, hk, hs, hθ₁]
    simp
    ring

private theorem expNeZero_10 :
    expInProof_18 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 ≠ 0 := by
  set f : (Fin g → ℤ) → ℝ := fun n => Real.exp (-(Real.pi * ∑ j, ((n j : ℝ) + 0) ^ 2)) with hf
  have htermImpl : ∀ n : Fin g → ℤ,
      exp (Real.pi * I * ((eqnInProof n + 0) ⬝ᵥ (I • (1 : Matrix (Fin g) (Fin g) ℂ)) *ᵥ
          (eqnInProof n + 0)) + 2 * Real.pi * I * ((eqnInProof n + 0) ⬝ᵥ (0 + 0))) =
        ((f n : ℝ) : ℂ) := by
    intro n
    rw [hf, Complex.ofReal_exp]
    congr 1
    simp only [add_zero, dotProduct_zero, mul_zero, smul_mulVec, one_mulVec]
    rw [dotProduct_smul, smul_eq_mul]
    simp only [eqnInProof, dotProduct]
    push_cast
    simp only [sq]
    linear_combination (↑Real.pi * ∑ j, (n j : ℂ) * (n j : ℂ)) * I_sq
  have hsum : Summable f := by
    have hprodImpl := OfNonnegOfLeHasSumTheory.prodGt_5 (g := g)
      (fun _ n => Real.exp (-(Real.pi * ((n : ℝ) + 0) ^ 2))) (fun _ _ => (Real.exp_pos _).le)
      fun _ => OfNonnegOfLeHasSumTheory.summableGtExp_7 Real.pi_pos 0
    refine hprodImpl.congr fun n => ?_
    simp only [hf]
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hpos : 0 < ∑' n, f n := hsum.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have heq : expInProof_18 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 = ((∑' n, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold expInProof_18
    exact tsum_congr htermImpl
  rw [heq]
  exact_mod_cast hpos.ne'

private theorem siegelMatrix_2 : SiegelImpl (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul I, ?_⟩
  have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1]
  exact Matrix.PosDef.one

private theorem fromBlocksMemSymplecticGroup_2 {B : Matrix (Fin g) (Fin g) ℤ}
    (hB : B.IsSymm) : fromBlocks 1 0 (2 • B) 1 ∈ symplecticGroup (Fin g) ℤ :=
  SymplecticGroup.fromBlocks_mem_iff.2
    ⟨by rw [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_smul, hB.eq], by simp,
      by simp⟩

private theorem fromBlocksInProof_16 (B : Matrix (Fin g) (Fin g) ℤ) :
    ArithmeticAbelianHeightsCondition_3 2 (fromBlocks 1 0 (2 • B) 1) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [-nsmul_eq_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply]

theorem matrixFromBlocks_2 : MatrixIsSymmCondition_5 := by
  intro g B hB
  set γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 1 0 (2 • B) 1 with gcdInProof_6
  have hγ : γ ∈ symplecticGroup (Fin g) ℤ := fromBlocksMemSymplecticGroup_2 hB
  have h2 : ArithmeticAbelianHeightsCondition_3 2 γ := fromBlocksInProof_16 B
  set τ : Matrix (Fin g) (Fin g) ℂ := I • 1 with matrixInProof_982
  have hτ : SiegelImpl τ := siegelMatrix_2
  refine ⟨τ, hτ, ?_⟩
  obtain ⟨s, -, hs⟩ := sDistinct_3 hγ h2 hτ
  refine ⟨s, hs, ?_⟩
  have hden : matrixInProof_87 γ τ = (2 • B).map (Int.cast : ℤ → ℂ) * τ + 1 := by
    simp [matrixInProof_87, γ, fromBlocks_map]
  have hact : matrixInProof_64 γ τ = τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹ := by
    rw [matrixInProof_64, hden]
    simp [γ, fromBlocks_map]
  have hdetImpl : IsUnit (matrixInProof_87 γ τ).det := (castToBlocks_2 g γ hγ τ hτ).1
  rw [hden] at hdetImpl
  obtain ⟨κ, hκ, hθ⟩ := addEqExp_16 hτ hB hdetImpl
  have h0 := hs 0
  simp only [mulVec_zero, zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  rw [hact, ← expIdentity_172, hθ, expIdentity_172] at h0
  have hNeInProof : expInProof_18 τ 0 0 0 ≠ 0 := expNeZero_10
  have hSEqMulRightCancel : s = κ := (mul_right_cancel₀ hNeInProof h0).symm
  rw [hden, hSEqMulRightCancel, hκ]

end Arithmetic.AbelianHeights

