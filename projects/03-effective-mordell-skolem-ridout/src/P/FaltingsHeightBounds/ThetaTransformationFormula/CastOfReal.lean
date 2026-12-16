module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

private lemma castInProof_39 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    (fun j => (((A *ᵥ n) j : ℤ) : ℂ)) =
      A.map (Int.cast : ℤ → ℂ) *ᵥ fun j => (n j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private lemma ofRealInProof_6 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    (fun j => (((A *ᵥ x) j : ℝ) : ℂ)) =
      A.map (Complex.ofReal : ℝ → ℂ) *ᵥ fun j => (x j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private def toFunInvFun_10 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun m := (U⁻¹)ᵀ *ᵥ m
  left_inv n := by
    show (U⁻¹)ᵀ *ᵥ (Uᵀ *ᵥ n) = n
    rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv m := by
    show Uᵀ *ᵥ ((U⁻¹)ᵀ *ᵥ m) = m
    rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

theorem castOfReal : MatrixSiegelCondition_93 := by
  intro g τ _ U hU α β
  set chartAsIdeal := U.map (Int.cast : ℤ → ℝ) with hUInclusion
  set PointwiseStopTheory := U.map (Int.cast : ℤ → ℂ) with boundInProof_9
  have injectiveAlgebraMap_27 : chartAsIdeal.map (Complex.ofReal : ℝ → ℂ) = PointwiseStopTheory := by
    simp [hUInclusion, boundInProof_9, Matrix.map_map, Function.comp_def]
  have hdetImpl : IsUnit chartAsIdeal.det := by
    have h := hU.map (Int.castRingHom ℝ)
    rw [RingHom.map_det] at h
    exact h
  have hβ : chartAsIdeal *ᵥ (chartAsIdeal⁻¹ *ᵥ β) = β := by
    rw [mulVec_mulVec, mul_nonsing_inv chartAsIdeal hdetImpl, one_mulVec]
  unfold expInProof_26
  conv_rhs => rw [← (toFunInvFun_10 U hU).tsum_eq]
  congr 1
  funext n
  set u : Fin g → ℂ := fun j => (n j : ℂ) + α j
  have hshift : (fun j => ((((toFunInvFun_10 U hU) n) j : ℤ) : ℂ) +
      (((chartAsIdealᵀ *ᵥ α) j : ℝ) : ℂ)) = PointwiseStopTheoryᵀ *ᵥ u := by
    have h1 := castInProof_39 Uᵀ n
    have h2 := ofRealInProof_6 chartAsIdealᵀ α
    rw [transpose_map] at h1 h2
    rw [← boundInProof_9] at h1
    rw [injectiveAlgebraMap_27] at h2
    change (fun j => (((Uᵀ *ᵥ n) j : ℤ) : ℂ) + (((chartAsIdealᵀ *ᵥ α) j : ℝ) : ℂ)) = _
    funext j
    rw [congrFun h1 j, congrFun h2 j, ← Pi.add_apply, ← mulVec_add]
    rfl
  have hlinImpl : PointwiseStopTheory *ᵥ (fun j => (((chartAsIdeal⁻¹ *ᵥ β) j : ℝ) : ℂ)) = fun j => (β j : ℂ) := by
    have h3 := ofRealInProof_6 chartAsIdeal (chartAsIdeal⁻¹ *ᵥ β)
    rw [injectiveAlgebraMap_27, hβ] at h3
    exact h3.symm
  have hq : u ⬝ᵥ (PointwiseStopTheory * τ * PointwiseStopTheoryᵀ) *ᵥ u = (PointwiseStopTheoryᵀ *ᵥ u) ⬝ᵥ τ *ᵥ (PointwiseStopTheoryᵀ *ᵥ u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hl : (PointwiseStopTheoryᵀ *ᵥ u) ⬝ᵥ (fun j => (((chartAsIdeal⁻¹ *ᵥ β) j : ℝ) : ℂ)) =
      u ⬝ᵥ fun j => (β j : ℂ) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, hlinImpl]
  rw [hshift, hq, hl]

end Arithmetic.AbelianHeights
