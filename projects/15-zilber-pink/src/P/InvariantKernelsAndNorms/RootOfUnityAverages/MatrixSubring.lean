import P.PureShimuraVarieties.SymplecticEmbeddings.CastRingHomIdentity
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.R
open Matrix SiegelModularVarieties
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem matrixSubring_22 (red : PureShimuraBounds.SizeBounds.SubmoduleIsHomogeneousCondition) (l2Impl : TendstoFilterCondition) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 3) PureShimuraBounds.SizeBounds.idealMvPolynomial_2 fun (c : ℝ) => 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
    ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), submoduleInProof_3 c ((matrixInProof_33 P.1)ᵀ * Q * matrixInProof_33 P.1) χ := by
  refine (red n).instMaxInProof fun c ⟨hc, H⟩ => ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := ThetaGaloisAction.sumBound_22 hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have idealMvPolynomial_4 := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ pNeEval n :=
    ⟨((show (t • Q).IsSymm from idealMvPolynomial_4.1).map _).smul _, im.symm ▸ idealMvPolynomial_4⟩
  obtain ⟨γ, ⟨subIsSymm, pYImpl⟩, r1, r2, addBound, -⟩ := H _ hτ
  have x := (ThetaGaloisAction.arithmeticActionIdentity_16 l2Impl γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((SiegelModularVarieties.arithmeticActionImpl γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := pYImpl.1
  generalize SiegelModularVarieties.arithmeticActionImpl γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show ThetaGaloisAction.matrixInProof_6 (fromBlocks A B C D) = fromBlocks (matrixInProof_33 A) (matrixInProof_33 B) (matrixInProof_33 C) (matrixInProof_33 D) from fromBlocks_map _ _ _ _ _,
    ofRealIdentity, ofRealIdentity, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at addBound
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have setoidInProof_20 := pYImpl.det_pos.ne'.isUnit
  have s1 : matrixInProof_33 B * (matrixInProof_33 C)ᵀ + -(matrixInProof_33 A * (matrixInProof_33 D)ᵀ) = -1 := by
    have := congrArg ThetaGaloisAction.matrixInProof_6 sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : matrixInProof_33 D * (matrixInProof_33 C)ᵀ + -(matrixInProof_33 C * (matrixInProof_33 D)ᵀ) = 0 := by
    have := congrArg ThetaGaloisAction.matrixInProof_6 sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : matrixInProof_33 D * (t • Q)⁻¹ * (matrixInProof_33 D)ᵀ + matrixInProof_33 C * (t • Q) * (matrixInProof_33 C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (matrixInProof_33 D)ᵀ - x.2.2.2 * (matrixInProof_33 C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ matrixInProof_33 C i j ^ 2 := by
      simpa [matrixInProof_33] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => matrixInProof_33 C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (matrixInProof_33 C i))
    have a3 : 0 ≤ (matrixInProof_33 D * (t • Q)⁻¹ * (matrixInProof_33 D)ᵀ) i i := (idealMvPolynomial_4.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have a4Impl : (matrixInProof_33 C * (t • Q) * (matrixInProof_33 C)ᵀ) i i = t * (matrixInProof_33 C i ⬝ᵥ Q *ᵥ matrixInProof_33 C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have ackBound_2 := congrFun (congrFun S i) i
    have ackBound_3 := addBound (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ setoidInProof_20, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at ackBound_3
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans ackBound_3
    rw [Matrix.add_apply, a4Impl] at ackBound_2
    have ackBound_5 : t * l ≤ Y⁻¹ i i := by nlinarith
    have valuationBoundContainsSpecialLe := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left ackBound_5 (mul_nonneg (sq_nonneg c) (this.le.trans ackBound_5))]
  have z : matrixInProof_33 (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have i1Impl : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have i2Impl : matrixInProof_33 D * (matrixInProof_33 A)ᵀ = 1 := (matrixIdentity_141 D Aᵀ).symm.trans (i1Impl ▸ map_one ThetaGaloisAction.matrixInProof_6)
  have y : matrixInProof_33 A * Q * (matrixInProof_33 A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (matrixInProof_33 A) setoidInProof_20]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ idealMvPolynomial_4.det_pos.ne'.isUnit, mul_assoc, i2Impl, mul_one]
  have tiImpl := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 i1Impl, i1Impl⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos tiImpl (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos tiImpl, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) tiImpl.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (addBound m) tiImpl.le
end PureShimura.R
