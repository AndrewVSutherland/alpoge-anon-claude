import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm

noncomputable section
namespace SiegelModularVarieties.FromColsFromRowsEqFromBlocksAddTheory
open Matrix Complex
variable {g : ℕ}

theorem toCIdentity (A B : matrixSymplecticGroup g ℝ) : toC (A * B) = toC A * toC B := by
  simp only [toC]; exact Matrix.map_mul (f := Complex.ofRealHom)

theorem toCIdentity_5 (A B : matrixSymplecticGroup g ℝ) : toC (A + B) = toC A + toC B := by
  ext i j; simp [toC]

theorem toCIdentity_3 (A B : matrixSymplecticGroup g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

theorem toCEqOne : toC (1 : matrixSymplecticGroup g ℝ) = 1 := by
  ext i j; simp [toC, one_apply]; split_ifs <;> simp

theorem toCIdentity_12 (A : matrixSymplecticGroup g ℝ) : toC Aᵀ = (toC A)ᵀ := by
  ext i j; simp [toC]

theorem toCIdentity_9 : toC (J (Fin g) ℝ) = J (Fin g) ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [toC, Matrix.J, one_apply] <;> split_ifs <;> simp

theorem injectiveToC : Function.Injective (toC : matrixSymplecticGroup g ℝ → matrixSymplecticGroup g ℂ) :=
  Matrix.map_injective Complex.ofReal_injective

theorem toCIdentity_6 (A : matrixSymplecticGroup g ℝ) : (toC A).map (starRingEnd ℂ) = toC A := by
  ext i j; simp [toC]

theorem grpOverIdentity_11 (τ : Pt g) : grpOver (grpOver τ) = τ := by
  ext i j; simp [grpOver]

theorem matrixIdentity_662 (τ : Pt g) : (matrixInProof_37 τ).map (starRingEnd ℂ) = matrixInProof_37 (grpOver τ) := by
  ext i j; rcases i with i | i <;> simp [matrixInProof_37, grpOver]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem matrixIdentity_853 (τ : Pt g) : (matrixInProof_36 τ).map (starRingEnd ℂ) = matrixInProof_36 (grpOver τ) := by
  ext i j; rcases j with j | j <;> simp [matrixInProof_36, grpOver]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem matrixEqZero_54 (τ : Pt g) : matrixInProof_36 τ * matrixInProof_37 τ = 0 := by
  simp [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows]

theorem matrixEqOfReal (τ : Pt g) : matrixInProof_36 (grpOver τ) * matrixInProof_37 τ = (2 * I) • (τ.map im).map ofReal := by
  simp only [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [grpOver, Complex.ext_iff]; ring

theorem matrixEqOfReal_2 (τ : Pt g) : matrixInProof_36 τ * matrixInProof_37 (grpOver τ) = -((2 * I) • (τ.map im).map ofReal) := by
  simp only [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [grpOver, Complex.ext_iff]; ring

private theorem toCIdentity_19 {κ : Type} [Fintype κ] (A : matrixSymplecticGroup g ℝ) (M : Matrix (idealMvPowerSeries_2 g) κ ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, toCIdentity_6]

private theorem starRingEndIdentity_7 {κ ι : Type} (c : ℂ) (M : Matrix κ ι ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

private theorem ofRealEqOne_4 {τ : Pt g} (h : τ ∈ pNeEval g) :
    ((τ.map im)⁻¹).map ofReal * (τ.map im).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = ((τ.map im)⁻¹ * τ.map im).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem ofRealEqOne_5 {τ : Pt g} (h : τ ∈ pNeEval g) :
    (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = (τ.map im * (τ.map im)⁻¹).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem addEqStarRingEnd (τ : Pt g) : grpOver τ = τ - (2 * I) • (τ.map im).map ofReal := by
  ext i j; simp [grpOver, Complex.ext_iff]; ring

theorem split {τ : Pt g} (h : τ ∈ pNeEval g) :
    matrixInProof_37 τ * ((τ.map im)⁻¹).map ofReal * matrixInProof_36 (grpOver τ) -
      matrixInProof_37 (grpOver τ) * ((τ.map im)⁻¹).map ofReal * matrixInProof_36 τ = (2 * I) • 1 := by
  have hWY := ofRealEqOne_4 h
  have hYW := ofRealEqOne_5 h
  have hOfRealIdentity : ∀ M : Pt g, (τ.map im).map ofReal * (((τ.map im)⁻¹).map ofReal * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hYW, Matrix.one_mul]
  simp only [matrixInProof_37, matrixInProof_36, Matrix.mul_assoc, Matrix.mul_fromCols, fromRows_mul, Matrix.one_mul,
    Matrix.mul_one, fromCols_fromRows_eq_fromBlocks]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  rw [addEqStarRingEnd τ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, hWY, hYW, hOfRealIdentity, Matrix.mul_one, smul_zero] <;> abel

theorem toCEqMatrix_2 {τ : Pt g} (h : τ ∈ pNeEval g) : toC (ofRealIdentity τ) * matrixInProof_37 τ = I • matrixInProof_37 τ :=
  (((coefficientNormInProof_2 g).1 τ h).2.2.2.2 (ofRealIdentity τ)).2 rfl

theorem toCEqMatrix_5 {τ : Pt g} (h : τ ∈ pNeEval g) : toC (ofRealIdentity τ) * matrixInProof_37 (grpOver τ) = (-I) • matrixInProof_37 (grpOver τ) := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (toCEqMatrix_2 h)
  simp only [toCIdentity_19, starRingEndIdentity_7, matrixIdentity_662, Complex.conj_I] at e
  exact e

theorem matrixIdentity_588 {τ : Pt g} (h : τ ∈ pNeEval g) : matrixInProof_36 (grpOver τ) * toC (ofRealIdentity τ) = I • matrixInProof_36 (grpOver τ) := by
  have key : (2 * I) • (matrixInProof_36 (grpOver τ) * toC (ofRealIdentity τ)) = (2 * I) • (I • matrixInProof_36 (grpOver τ)) := by
    rw [← Matrix.mul_one (matrixInProof_36 (grpOver τ) * toC (ofRealIdentity τ)), ← Matrix.mul_smul, ← split h]
    have e1 : matrixInProof_36 (grpOver τ) * toC (ofRealIdentity τ) * (matrixInProof_37 τ * ((τ.map im)⁻¹).map ofReal * matrixInProof_36 (grpOver τ)) =
        I • ((2 * I) • matrixInProof_36 (grpOver τ)) := by
      rw [show matrixInProof_36 (grpOver τ) * toC (ofRealIdentity τ) * (matrixInProof_37 τ * ((τ.map im)⁻¹).map ofReal * matrixInProof_36 (grpOver τ)) =
        matrixInProof_36 (grpOver τ) * (toC (ofRealIdentity τ) * matrixInProof_37 τ) * ((τ.map im)⁻¹).map ofReal * matrixInProof_36 (grpOver τ) by
          simp only [Matrix.mul_assoc]]
      rw [toCEqMatrix_2 h, Matrix.mul_smul, matrixEqOfReal, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, ofRealEqOne_5 h]; simp
    have e2 : matrixInProof_36 (grpOver τ) * toC (ofRealIdentity τ) * (matrixInProof_37 (grpOver τ) * ((τ.map im)⁻¹).map ofReal * matrixInProof_36 τ) = 0 := by
      rw [show matrixInProof_36 (grpOver τ) * toC (ofRealIdentity τ) * (matrixInProof_37 (grpOver τ) * ((τ.map im)⁻¹).map ofReal * matrixInProof_36 τ) =
        matrixInProof_36 (grpOver τ) * (toC (ofRealIdentity τ) * matrixInProof_37 (grpOver τ)) * ((τ.map im)⁻¹).map ofReal * matrixInProof_36 τ by
          simp only [Matrix.mul_assoc]]
      rw [toCEqMatrix_5 h, Matrix.mul_smul, matrixEqZero_54]; simp
    rw [Matrix.mul_sub, e1, e2, sub_zero, smul_comm]
  exact smul_right_injective _ (by simp) key

theorem matrixIdentity_225 {τ : Pt g} (h : τ ∈ pNeEval g) : matrixInProof_36 τ * toC (ofRealIdentity τ) = (-I) • matrixInProof_36 τ := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (matrixIdentity_588 h)
  simp only [Matrix.map_mul, toCIdentity_6, starRingEndIdentity_7, matrixIdentity_853, grpOverIdentity_11,
    Complex.conj_I] at e
  exact e

theorem aEqB_46 {τ : Pt g} (h : τ ∈ pNeEval g) {A B : matrixSymplecticGroup g ℝ}
    (hAB : toC A * matrixInProof_37 τ = toC B * matrixInProof_37 τ) : A = B := by
  have hc : toC A * matrixInProof_37 (grpOver τ) = toC B * matrixInProof_37 (grpOver τ) := by
    have e := congrArg (Matrix.map · (starRingEnd ℂ)) hAB
    simp only [toCIdentity_19, matrixIdentity_662] at e
    exact e
  apply injectiveToC
  have key : (2 * I) • toC A = (2 * I) • toC B := by
    rw [← Matrix.mul_one (toC A), ← Matrix.mul_one (toC B), ← Matrix.mul_smul, ← Matrix.mul_smul,
      ← split h]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hAB, hc]
  exact smul_right_injective _ (by simp) key

theorem toCEqStarRingEnd (τ s : Pt g) : toC (complexOrderIsSymm τ s) = xiImpl τ s + (xiImpl τ s).map (starRingEnd ℂ) := by
  ext i j; simp [toC, complexOrderIsSymm, Complex.add_conj]

theorem starRingEndEqMatrix (τ s : Pt g) :
    (xiImpl τ s).map (starRingEnd ℂ) = matrixInProof_37 τ * s.map (starRingEnd ℂ) * matrixInProof_36 τ := by
  simp only [xiImpl, Matrix.map_mul, matrixIdentity_662, matrixIdentity_853, grpOverIdentity_11]

theorem tEqSupport (τ s : Pt g) : matrixInProof_36 τ * toC (complexOrderIsSymm τ s) * matrixInProof_37 τ =
    (4 : ℂ) • ((τ.map im).map ofReal * s * (τ.map im).map ofReal) := by
  rw [toCEqStarRingEnd, starRingEndEqMatrix, Matrix.mul_add, Matrix.add_mul]
  have e1 : matrixInProof_36 τ * xiImpl τ s * matrixInProof_37 τ =
      (matrixInProof_36 τ * matrixInProof_37 (grpOver τ)) * s * (matrixInProof_36 (grpOver τ) * matrixInProof_37 τ) := by simp only [xiImpl, Matrix.mul_assoc]
  have e2 : matrixInProof_36 τ * (matrixInProof_37 τ * s.map (starRingEnd ℂ) * matrixInProof_36 τ) * matrixInProof_37 τ =
      (matrixInProof_36 τ * matrixInProof_37 τ) * s.map (starRingEnd ℂ) * (matrixInProof_36 τ * matrixInProof_37 τ) := by simp only [Matrix.mul_assoc]
  rw [e1, e2, matrixEqZero_54, matrixEqOfReal_2, matrixEqOfReal]
  simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_neg, smul_smul, ← neg_smul]; congr 1; linear_combination (-4 : ℂ) * Complex.I_sq

theorem toCIdentity_13 {τ : Pt g} (h : τ ∈ pNeEval g) (s : Pt g) : toC (ofRealIdentity τ) * xiImpl τ s = (-I) • xiImpl τ s := by
  simp only [xiImpl, ← Matrix.mul_assoc, toCEqMatrix_5 h, Matrix.smul_mul]

theorem toCIdentity_11 {τ : Pt g} (h : τ ∈ pNeEval g) (s : Pt g) : xiImpl τ s * toC (ofRealIdentity τ) = I • xiImpl τ s := by
  simp only [xiImpl, Matrix.mul_assoc, matrixIdentity_588 h, Matrix.mul_smul]

theorem addIdentity_365 (τ s t : Pt g) : xiImpl τ (s + t) = xiImpl τ s + xiImpl τ t := by
  simp only [xiImpl, Matrix.mul_add, Matrix.add_mul]

theorem matrixMulSmulEq (τ s : Pt g) (c : ℂ) : xiImpl τ (c • s) = c • xiImpl τ s := by
  simp only [xiImpl, Matrix.mul_smul, Matrix.smul_mul]

end SiegelModularVarieties.FromColsFromRowsEqFromBlocksAddTheory
