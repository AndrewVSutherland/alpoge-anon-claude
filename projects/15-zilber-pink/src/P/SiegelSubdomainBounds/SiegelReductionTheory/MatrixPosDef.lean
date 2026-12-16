import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.Split

noncomputable section
namespace SiegelModularVarieties.TransposeFromColsConjTransposeTheory
open Matrix Complex SiegelModularVarieties.FromColsFromRowsEqFromBlocksAddTheory
open scoped ComplexOrder
variable {g : ℕ}

theorem ofRealIdentity_12 (A B : Matrix (Fin g) (Fin g) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem toCIdentity_22 (A : matrixSymplecticGroup g ℝ) : toC (-A) = -toC A := by
  ext i j
  simp [toC]

theorem grpOverIdentity_43 (τ : Pt g) : (matrixInProof_36 (grpOver τ))ᴴ = (matrixInProof_36 τ)ᵀ := by
  have h := matrixIdentity_853 (grpOver τ)
  rw [grpOverIdentity_11] at h
  rw [Matrix.conjTranspose, Matrix.transpose_map, ← h]
  rfl

theorem mulIdentity_1313 {τ : Pt g} (hτ : τ.IsSymm) : J (Fin g) ℂ * matrixInProof_37 τ = -(matrixInProof_36 τ)ᵀ := by
  simp [Matrix.J, matrixInProof_37, matrixInProof_36, Matrix.fromBlocks_mul_fromRows, Matrix.transpose_fromCols, hτ.eq]

theorem xIdentity_160 {τ : Pt g} (h : τ ∈ pNeEval g) {X X' : matrixSymplecticGroup g ℂ}
    (h₁ : X * matrixInProof_37 τ = X' * matrixInProof_37 τ) (h₂ : X * matrixInProof_37 (grpOver τ) = X' * matrixInProof_37 (grpOver τ)) : X = X' := by
  have hs := split h
  have key : ∀ Z : matrixSymplecticGroup g ℂ, (2 * I) • Z = Z * matrixInProof_37 τ * ((τ.map im)⁻¹).map ofReal * matrixInProof_36 (grpOver τ) -
      Z * matrixInProof_37 (grpOver τ) * ((τ.map im)⁻¹).map ofReal * matrixInProof_36 τ := by
    intro Z
    have := congrArg (Z * ·) hs
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc] at this
    simp only [Matrix.mul_assoc]
    exact this.symm
  have hMulNeMulNeZero : (2 * I : ℂ) ≠ 0 := by simp
  apply smul_right_injective _ hMulNeMulNeZero
  simp only [key, h₁, h₂]


theorem toCEqStarRingEnd_3 {τ₀ : Pt g} (h : τ₀ ∈ pNeEval g) (s : Pt g) :
    toC (matrixInProof_17 τ₀ * (1 - complexOrderIsSymm τ₀ s * complexOrderIsSymm τ₀ s)) * matrixInProof_37 τ₀ =
      (I • (matrixInProof_36 τ₀)ᵀ) * (1 - s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) * s *
        ((2 * I) • (τ₀.map im).map ofReal)) := by
  have hY : toC (complexOrderIsSymm τ₀ s) = matrixInProof_37 (grpOver τ₀) * s * matrixInProof_36 (grpOver τ₀) +
      matrixInProof_37 τ₀ * s.map (starRingEnd ℂ) * matrixInProof_36 τ₀ := by
    rw [toCEqStarRingEnd, starRingEndEqMatrix]
    rfl
  have hToCIdentity_2 : toC (complexOrderIsSymm τ₀ s) * matrixInProof_37 τ₀ =
      matrixInProof_37 (grpOver τ₀) * s * ((2 * I) • (τ₀.map im).map ofReal) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (matrixInProof_37 τ₀ * _), matrixEqZero_54, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc (matrixInProof_37 (grpOver τ₀) * s), matrixEqOfReal]
  have hIndepIdentity : toC (complexOrderIsSymm τ₀ s) * matrixInProof_37 (grpOver τ₀) =
      matrixInProof_37 τ₀ * s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (matrixInProof_37 (grpOver τ₀) * s), matrixEqZero_54, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc (matrixInProof_37 τ₀ * _), matrixEqOfReal_2]
  have ecInProof_3 : toC (complexOrderIsSymm τ₀ s) * toC (complexOrderIsSymm τ₀ s) * matrixInProof_37 τ₀ = matrixInProof_37 τ₀ * (s.map (starRingEnd ℂ) *
      (-((2 * I) • (τ₀.map im).map ofReal)) * s * ((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [Matrix.mul_assoc, hToCIdentity_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hIndepIdentity]
    simp only [Matrix.mul_assoc]
  have hq : toC (matrixInProof_17 τ₀) = -(J (Fin g) ℂ * toC (ofRealIdentity τ₀)) := by
    rw [matrixInProof_17, toCIdentity_22, toCIdentity, toCIdentity_9]
  rw [toCIdentity, toCIdentity_3, toCEqOne, toCIdentity, hq, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, ecInProof_3,
    ← Matrix.mul_one (matrixInProof_37 τ₀), Matrix.mul_assoc (matrixInProof_37 τ₀) 1, Matrix.one_mul, ← Matrix.mul_sub,
    ← Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_assoc, toCEqMatrix_2 h, Matrix.mul_smul, mulIdentity_1313 h.1]
  simp

theorem grpOverEqOfReal_2 (τ₀ D : Pt g) :
    ((2 : ℂ) • ((matrixInProof_36 (grpOver τ₀))ᴴ * D * matrixInProof_36 (grpOver τ₀) + ((matrixInProof_36 (grpOver τ₀))ᴴ * D * matrixInProof_36 (grpOver τ₀))ᵀ)) * matrixInProof_37 τ₀ =
      (2 : ℂ) • ((matrixInProof_36 τ₀)ᵀ * D * ((2 * I) • (τ₀.map im).map ofReal)) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, grpOverIdentity_43, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc _ (matrixInProof_36 (grpOver τ₀)), matrixEqOfReal,
    Matrix.mul_assoc ((matrixInProof_36 (grpOver τ₀))ᵀ), Matrix.mul_assoc Dᵀ, matrixEqZero_54, Matrix.mul_zero, Matrix.mul_zero,
    add_zero]

theorem mulIdentity_1320 (W y t s : Pt g) (hW : W * y = 1) :
    I • (1 - t * -((2 * I) • y) * s * ((2 * I) • y)) =
      (2 : ℂ) • (((1 / 4 : ℂ) • W - t * y * s) * ((2 * I) • y)) := by
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
    smul_neg, smul_smul, Matrix.mul_assoc, hW, smul_sub, sub_neg_eq_add, smul_add]
  have e1 : I * (2 * I * (2 * I)) = -(2 * (2 * I)) := by
    ring_nf
    rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]
    ring
  have e2 : (2 : ℂ) * (2 * I * (1 / 4)) = I := by ring
  rw [e1, e2, neg_smul, ← sub_eq_add_neg]

theorem matrixPosDef_12 {τ₀ : Pt g} (h : τ₀ ∈ pNeEval g) {s : Pt g} (hs : s ∈ metricStrictBound τ₀) :
    (matrixInProof_17 τ₀ * (1 - complexOrderIsSymm τ₀ s * complexOrderIsSymm τ₀ s)).PosDef := by
  obtain ⟨hsym, hD⟩ := hs
  set D : Pt g := (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s
    with denInProof_12
  set H : matrixSymplecticGroup g ℂ := (matrixInProof_36 (grpOver τ₀))ᴴ * D * matrixInProof_36 (grpOver τ₀) with hH
  have hAlgebraMapEqValuationLeOneIff : ((τ₀.map im)⁻¹).map ofReal * (τ₀.map im).map ofReal = 1 := by
    rw [← ofRealIdentity_12, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit),
      Matrix.map_one _ ofReal_zero ofReal_one]
  have realInProof_43 : sᴴ = s.map (starRingEnd ℂ) := by
    rw [Matrix.conjTranspose, hsym.eq]
    rfl
  have hValuationEqBy : toC (matrixInProof_17 τ₀ * (1 - complexOrderIsSymm τ₀ s * complexOrderIsSymm τ₀ s)) * matrixInProof_37 τ₀ = ((2 : ℂ) • (H + Hᵀ)) * matrixInProof_37 τ₀ := by
    rw [toCEqStarRingEnd_3 h, hH, grpOverEqOfReal_2, denInProof_12, realInProof_43, Matrix.smul_mul, Matrix.mul_assoc (matrixInProof_36 τ₀)ᵀ,
      ← Matrix.mul_smul, ← Matrix.mul_smul, mulIdentity_1320 _ _ _ _ hAlgebraMapEqValuationLeOneIff]
  have hDrestrict : D.map (starRingEnd ℂ) = Dᵀ := by
    conv_rhs => rw [← (hD.1 : Dᴴ = D)]
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hHc : H.map (starRingEnd ℂ) = Hᵀ := by
    have hL : ((matrixInProof_36 (grpOver τ₀))ᴴ).map (starRingEnd ℂ) = (matrixInProof_36 (grpOver τ₀))ᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    have hL' := matrixIdentity_853 (grpOver τ₀)
    rw [grpOverIdentity_11] at hL'
    rw [hH, Matrix.map_mul, Matrix.map_mul, hL, hDrestrict, hL', Matrix.transpose_mul, Matrix.transpose_mul,
      grpOverIdentity_43, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hFc : ((2 : ℂ) • (H + Hᵀ)).map (starRingEnd ℂ) = (2 : ℂ) • (H + Hᵀ) := by
    have hStarRingEndIdentity_3 : Hᵀ.map (starRingEnd ℂ) = H := by
      rw [Matrix.transpose_map, hHc, Matrix.transpose_transpose]
    ext i j
    have a := congrFun (congrFun hHc i) j
    have b := congrFun (congrFun hStarRingEndIdentity_3 i) j
    simp only [Matrix.map_apply] at a b
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
      map_ofNat, a, b]
    ring
  have hR : toC (matrixInProof_17 τ₀ * (1 - complexOrderIsSymm τ₀ s * complexOrderIsSymm τ₀ s)) * matrixInProof_37 (grpOver τ₀) =
      ((2 : ℂ) • (H + Hᵀ)) * matrixInProof_37 (grpOver τ₀) := by
    have := congrArg (fun X => X.map (starRingEnd ℂ)) hValuationEqBy
    simp only [Matrix.map_mul] at this
    rwa [toCIdentity_6, matrixIdentity_662, hFc] at this
  have hE := xIdentity_160 h hValuationEqBy hR
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    apply injectiveToC
    rw [toCIdentity_12, hE, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  · intro x hx
    set pointSubmodule : idealMvPowerSeries_2 g → ℂ := fun i => (x i : ℂ) with hxc
    have hstar : star pointSubmodule = pointSubmodule := by
      funext i
      simp [pointSubmodule]
    have e1 : ((star x ⬝ᵥ (matrixInProof_17 τ₀ * (1 - complexOrderIsSymm τ₀ s * complexOrderIsSymm τ₀ s)) *ᵥ x : ℝ) : ℂ) =
        pointSubmodule ⬝ᵥ (toC (matrixInProof_17 τ₀ * (1 - complexOrderIsSymm τ₀ s * complexOrderIsSymm τ₀ s)) *ᵥ pointSubmodule) := by
      simp [pointSubmodule, toC, dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    have e3Impl : pointSubmodule ⬝ᵥ (H *ᵥ pointSubmodule) = star (matrixInProof_36 (grpOver τ₀) *ᵥ pointSubmodule) ⬝ᵥ (D *ᵥ (matrixInProof_36 (grpOver τ₀) *ᵥ pointSubmodule)) := by
      rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, hstar]
    have e2 : pointSubmodule ⬝ᵥ (((2 : ℂ) • (H + Hᵀ)) *ᵥ pointSubmodule) =
        4 * (star (matrixInProof_36 (grpOver τ₀) *ᵥ pointSubmodule) ⬝ᵥ (D *ᵥ (matrixInProof_36 (grpOver τ₀) *ᵥ pointSubmodule))) := by
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        Matrix.dotProduct_mulVec pointSubmodule Hᵀ, Matrix.vecMul_transpose, dotProduct_comm (H *ᵥ pointSubmodule), e3Impl,
        smul_eq_mul]
      ring
    have hu : matrixInProof_36 (grpOver τ₀) *ᵥ pointSubmodule ≠ 0 := by
      intro hu0
      have hconj : matrixInProof_36 τ₀ *ᵥ pointSubmodule = 0 := by
        funext i
        have := RingHom.map_mulVec (starRingEnd ℂ) (matrixInProof_36 (grpOver τ₀)) pointSubmodule i
        have hL' := matrixIdentity_853 (grpOver τ₀)
        rw [grpOverIdentity_11] at hL'
        rw [hu0, hL'] at this
        have hx' : ⇑(starRingEnd ℂ) ∘ pointSubmodule = pointSubmodule := hstar
        rw [hx'] at this
        simpa using this.symm
      have hspImpl := split h
      have h0 : ((2 * I) • (1 : matrixSymplecticGroup g ℂ)) *ᵥ pointSubmodule = 0 := by
        rw [← hspImpl, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hu0, ← Matrix.mulVec_mulVec pointSubmodule _ (matrixInProof_36 τ₀),
          hconj]
        simp
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      have hPointSubmoduleEqSmulEqZero : pointSubmodule = 0 := (smul_eq_zero.mp h0).resolve_left (by simp)
      apply hx
      funext i
      have := congrFun hPointSubmoduleEqSmulEqZero i
      simpa [pointSubmodule] using this
    have hpos := hD.dotProduct_mulVec_pos hu
    have h4 : (0 : ℂ) < ((star x ⬝ᵥ (matrixInProof_17 τ₀ * (1 - complexOrderIsSymm τ₀ s * complexOrderIsSymm τ₀ s)) *ᵥ x : ℝ) : ℂ) := by
      rw [e1, hE, e2]
      exact mul_pos (by norm_num) hpos
    exact_mod_cast h4

end SiegelModularVarieties.TransposeFromColsConjTransposeTheory
