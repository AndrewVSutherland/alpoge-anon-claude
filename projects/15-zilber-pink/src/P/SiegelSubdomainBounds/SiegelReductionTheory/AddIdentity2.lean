import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.SIdentityIsUnitIffNeZero
import P.SiegelSubdomainBounds.SiegelReductionTheory.Split

noncomputable section
namespace SiegelModularVarieties.RhsFromRowsMulTheory
open Matrix Complex
variable {g : ℕ}

private theorem grpOverEqZero (τ : Pt g) : matrixInProof_36 (grpOver τ) * matrixInProof_37 τ = τ - grpOver τ := by
  simp [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows, sub_eq_add_neg]

private theorem grpOverEqOne {τ : Pt g} (h : τ ∈ pNeEval g) : (τ - grpOver τ)⁻¹ * (τ - grpOver τ) = 1 := by
  have hy : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit
  have hyyImpl : (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
    have e : ((τ.map im) * (τ.map im)⁻¹).map ofReal =
        (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal := Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, Matrix.mul_nonsing_inv _ hy]
    simp
  have hw : (τ - grpOver τ) * ((2 * I)⁻¹ • ((τ.map im)⁻¹).map ofReal) = 1 := by
    rw [← grpOverEqZero, FromColsFromRowsEqFromBlocksAddTheory.matrixEqOfReal, Matrix.smul_mul, Matrix.mul_smul, hyyImpl, smul_smul,
      mul_inv_cancel₀ (by simp), one_smul]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hw)

private theorem toCEqMatrix_3 (τ₀ s : Pt g) :
    toC (complexOrderIsSymm τ₀ s) * matrixInProof_37 τ₀ = matrixInProof_37 (grpOver τ₀) * (s * (τ₀ - grpOver τ₀)) := by
  rw [FromColsFromRowsEqFromBlocksAddTheory.toCEqStarRingEnd, Matrix.add_mul, FromColsFromRowsEqFromBlocksAddTheory.starRingEndEqMatrix]
  simp only [xiImpl, Matrix.mul_assoc, FromColsFromRowsEqFromBlocksAddTheory.matrixEqZero_54, Matrix.mul_zero, add_zero, grpOverEqZero]

private theorem toCEqMatrix_4 {τ₀ s : Pt g} (h : τ₀ ∈ pNeEval g)
    (hd : ((τ₀ - grpOver τ₀)⁻¹ + s).det ≠ 0) :
    toC (1 + complexOrderIsSymm τ₀ s) * matrixInProof_37 τ₀ = matrixInProof_37 (grpOverComplexOrder τ₀ s) * (1 + s * (τ₀ - grpOver τ₀)) := by
  have h1 := grpOverEqOne h
  have h2 : ((τ₀ - grpOver τ₀)⁻¹ + s)⁻¹ * ((τ₀ - grpOver τ₀)⁻¹ + s) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit hd)
  have h3 : ((τ₀ - grpOver τ₀)⁻¹ + s)⁻¹ * (1 + s * (τ₀ - grpOver τ₀)) = τ₀ - grpOver τ₀ := by
    have : 1 + s * (τ₀ - grpOver τ₀) = ((τ₀ - grpOver τ₀)⁻¹ + s) * (τ₀ - grpOver τ₀) := by
      rw [Matrix.add_mul, h1]
    rw [this, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have top : grpOverComplexOrder τ₀ s * (1 + s * (τ₀ - grpOver τ₀)) = τ₀ + grpOver τ₀ * (s * (τ₀ - grpOver τ₀)) := by
    rw [grpOverComplexOrder, Matrix.add_mul, h3, Matrix.mul_add, Matrix.mul_one]
    abel
  rw [FromColsFromRowsEqFromBlocksAddTheory.toCIdentity_5, FromColsFromRowsEqFromBlocksAddTheory.toCEqOne, Matrix.add_mul, Matrix.one_mul, toCEqMatrix_3]
  simp only [matrixInProof_37, fromRows_mul, Matrix.one_mul, top]
  ext i j
  rcases i with i | i <;> simp

theorem addIdentity_391 {τ₀ : Pt g} (h : τ₀ ∈ pNeEval g) {s : Pt g} (hs : s ∈ metricStrictBound τ₀) :
    ofRealIdentity (grpOverComplexOrder τ₀ s) * (1 + complexOrderIsSymm τ₀ s) = (1 + complexOrderIsSymm τ₀ s) * ofRealIdentity τ₀ := by
  obtain ⟨hu, -, hd⟩ := (sIdentityIsUnitIffNeZero g τ₀ h).2.1 s hs
  have key := toCEqMatrix_4 h hd
  apply FromColsFromRowsEqFromBlocksAddTheory.aEqB_46 h
  have lhs : toC (ofRealIdentity (grpOverComplexOrder τ₀ s) * (1 + complexOrderIsSymm τ₀ s)) * matrixInProof_37 τ₀ =
      I • (matrixInProof_37 (grpOverComplexOrder τ₀ s) * (1 + s * (τ₀ - grpOver τ₀))) := by
    rw [FromColsFromRowsEqFromBlocksAddTheory.toCIdentity, Matrix.mul_assoc, key, ← Matrix.mul_assoc, FromColsFromRowsEqFromBlocksAddTheory.toCEqMatrix_2 hu,
      Matrix.smul_mul]
  have rhs : toC ((1 + complexOrderIsSymm τ₀ s) * ofRealIdentity τ₀) * matrixInProof_37 τ₀ =
      I • (matrixInProof_37 (grpOverComplexOrder τ₀ s) * (1 + s * (τ₀ - grpOver τ₀))) := by
    rw [FromColsFromRowsEqFromBlocksAddTheory.toCIdentity, Matrix.mul_assoc, FromColsFromRowsEqFromBlocksAddTheory.toCEqMatrix_2 h, Matrix.mul_smul, key]
  rw [lhs, rhs]

end SiegelModularVarieties.RhsFromRowsMulTheory
