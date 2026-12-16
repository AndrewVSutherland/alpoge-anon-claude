import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.Split

noncomputable section
namespace SiegelModularVarieties.TransposeNonsingInvMulRightApplyTheory
open Matrix Complex SiegelModularVarieties.FromColsFromRowsEqFromBlocksAddTheory
variable {g : ℕ}

theorem mulIdentity_933 {σ : Pt g} (hσ : σ.IsSymm) : (matrixInProof_37 σ)ᵀ = -(matrixInProof_36 σ * J (Fin g) ℂ) := by
  ext i j
  rcases j with j | j <;>
    simp [matrixInProof_37, matrixInProof_36, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem mulIdentity_1139 {σ : Pt g} (hσ : σ.IsSymm) : (matrixInProof_36 σ)ᵀ = -(J (Fin g) ℂ * matrixInProof_37 σ) := by
  ext i j
  rcases i with i | i <;>
    simp [matrixInProof_37, matrixInProof_36, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem addEqZero_35 {σ t : Pt g} (hσ : σ.IsSymm) (ht : t.IsSymm) :
    (matrixInProof_37 σ * t * matrixInProof_36 σ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * (matrixInProof_37 σ * t * matrixInProof_36 σ) = 0 := by
  rw [transpose_mul, transpose_mul, mulIdentity_933 hσ, mulIdentity_1139 hσ, ht.eq]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg, J_squared, Matrix.mul_one]
  abel

theorem starRingEndIdentity_7 {m n : Type} (c : ℂ) (M : Matrix m n ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j
  simp

theorem isSymmGrpOver {τ₀ : Pt g} (h : τ₀ ∈ pNeEval g) {s : Pt g} (hs : s.IsSymm) : SubringIsHomogeneousOneData (complexOrderIsSymm τ₀ s) := by
  have hτ : τ₀.IsSymm := h.1
  have hb : (grpOver τ₀).IsSymm := hτ.map _
  have hs' : (s.map (starRingEnd ℂ)).IsSymm := hs.map _
  show (complexOrderIsSymm τ₀ s)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * complexOrderIsSymm τ₀ s = 0
  apply injectiveToC
  have e1 := addEqZero_35 hb hs
  have e2 := addEqZero_35 hτ hs'
  rw [← starRingEndEqMatrix] at e2
  have hz : toC (0 : matrixSymplecticGroup g ℝ) = 0 := by ext i j; simp [toC]
  rw [toCIdentity_5, toCIdentity, toCIdentity, toCIdentity_12, toCIdentity_9, toCEqStarRingEnd, hz, transpose_add,
    Matrix.add_mul, Matrix.mul_add]
  have e1' : (xiImpl τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * xiImpl τ₀ s = 0 := e1
  calc _ = ((xiImpl τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * xiImpl τ₀ s) +
        (((xiImpl τ₀ s).map (starRingEnd ℂ))ᵀ * J (Fin g) ℂ +
          J (Fin g) ℂ * (xiImpl τ₀ s).map (starRingEnd ℂ)) := by abel
    _ = 0 := by rw [e1', e2, add_zero]

theorem linearMapMemKerMem {τ₀ : Pt g} (h : τ₀ ∈ pNeEval g) (s : Pt g) : complexOrderIsSymm τ₀ s ∈ normLeSingle τ₀ := by
  rw [normLeSingle, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  apply injectiveToC
  have hz : toC (0 : matrixSymplecticGroup g ℝ) = 0 := by ext i j; simp [toC]
  have c1 := toCIdentity_13 h s
  have c2 := toCIdentity_11 h s
  have c3Impl : toC (ofRealIdentity τ₀) * (xiImpl τ₀ s).map (starRingEnd ℂ) = I • (xiImpl τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c1
    simp only [Matrix.map_mul, toCIdentity_6, starRingEndIdentity_7] at this
    simpa using this
  have ofNatCond : (xiImpl τ₀ s).map (starRingEnd ℂ) * toC (ofRealIdentity τ₀) = (-I) • (xiImpl τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c2
    simp only [Matrix.map_mul, toCIdentity_6, starRingEndIdentity_7] at this
    simpa using this
  rw [toCIdentity_5, toCIdentity, toCIdentity, toCEqStarRingEnd, hz, Matrix.mul_add, Matrix.add_mul, c1, c2, c3Impl, ofNatCond]
  simp only [neg_smul]
  abel

theorem grpOverEqZero {τ₀ : Pt g} (h : τ₀ ∈ pNeEval g) {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ normLeSingle τ₀) :
    matrixInProof_36 (grpOver τ₀) * toC Y * matrixInProof_37 τ₀ = 0 := by
  rw [normLeSingle, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at hY
  have hc : toC (ofRealIdentity τ₀) * toC Y = -(toC Y * toC (ofRealIdentity τ₀)) := by
    rw [← toCIdentity, ← toCIdentity, eq_neg_iff_add_eq_zero, ← toCIdentity_5, hY]
    ext i j; simp [toC]
  have e1 : matrixInProof_36 (grpOver τ₀) * (toC (ofRealIdentity τ₀) * toC Y) * matrixInProof_37 τ₀ = I • (matrixInProof_36 (grpOver τ₀) * toC Y * matrixInProof_37 τ₀) := by
    rw [← Matrix.mul_assoc, matrixIdentity_588 h]
    simp only [Matrix.smul_mul]
  have e2 : matrixInProof_36 (grpOver τ₀) * (toC (ofRealIdentity τ₀) * toC Y) * matrixInProof_37 τ₀ =
      -(I • (matrixInProof_36 (grpOver τ₀) * toC Y * matrixInProof_37 τ₀)) := by
    rw [hc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, toCEqMatrix_2 h]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have e3Impl : (2 * I) • (matrixInProof_36 (grpOver τ₀) * toC Y * matrixInProof_37 τ₀) = 0 := by
    rw [two_mul, add_smul]
    rw [e1] at e2
    rw [eq_neg_iff_add_eq_zero] at e2
    exact e2
  exact (smul_eq_zero.mp e3Impl).resolve_left (by simp [Complex.I_ne_zero])

theorem isSymmEqY {τ₀ : Pt g} (h : τ₀ ∈ pNeEval g) {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ normLeSingle τ₀)
    (hS : SubringIsHomogeneousOneData Y) : ∃! s : Pt g, s.IsSymm ∧ complexOrderIsSymm τ₀ s = Y := by
  have hτ : τ₀.IsSymm := h.1
  set y : Matrix (Fin g) (Fin g) ℝ := τ₀.map im with hy
  have hdetImpl : IsUnit y.det := (h.2.det_pos).ne'.isUnit
  have hIsSymmIdentity_4 : y.IsSymm := hτ.map _
  set y' : Pt g := y.map ofReal with hy'
  set W : Pt g := (y⁻¹).map ofReal with hW
  have key : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have hWyImpl : W * y' = 1 := by
    rw [hW, hy', ← key, Matrix.nonsing_inv_mul _ hdetImpl, Matrix.map_one _ ofReal_zero ofReal_one]
  have hyWImpl : y' * W = 1 := by
    rw [hW, hy', ← key, Matrix.mul_nonsing_inv _ hdetImpl, Matrix.map_one _ ofReal_zero ofReal_one]
  have hsplit : matrixInProof_37 τ₀ * W * matrixInProof_36 (grpOver τ₀) - matrixInProof_37 (grpOver τ₀) * W * matrixInProof_36 τ₀ = (2 * I) • 1 := split h
  have hz0Impl : matrixInProof_36 (grpOver τ₀) * (toC Y * matrixInProof_37 τ₀) = 0 := by
    rw [← Matrix.mul_assoc]; exact grpOverEqZero h hY
  have hIndepIdentity : matrixInProof_37 (grpOver τ₀) * (W * (matrixInProof_36 τ₀ * (toC Y * matrixInProof_37 τ₀))) = -((2 * I) • (toC Y * matrixInProof_37 τ₀)) := by
    have := congrArg (· * (toC Y * matrixInProof_37 τ₀)) hsplit
    simp only [Matrix.sub_mul, Matrix.mul_assoc, hz0Impl, Matrix.mul_zero, zero_sub, Matrix.smul_mul,
      Matrix.one_mul] at this
    rw [← this, neg_neg]
  have logInProof_158 : (toC Y)ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * toC Y) := by
    have := congrArg toC hS
    rw [toCIdentity_5, toCIdentity, toCIdentity, toCIdentity_12, toCIdentity_9] at this
    rw [eq_neg_iff_add_eq_zero, this]
    ext i j; simp [toC]
  have hWT : Wᵀ = W := by
    rw [hW, ← Matrix.transpose_map, Matrix.transpose_nonsing_inv, hIsSymmIdentity_4.eq]
  have hLogLePow_14 : (matrixInProof_36 τ₀ * toC Y * matrixInProof_37 τ₀)ᵀ = matrixInProof_36 τ₀ * toC Y * matrixInProof_37 τ₀ := by
    rw [transpose_mul, transpose_mul, mulIdentity_933 hτ, mulIdentity_1139 hτ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have hJJ : ∀ X : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ, J (Fin g) ℂ * (J (Fin g) ℂ * X) = -X := by
      intro X; rw [← Matrix.mul_assoc, J_squared, Matrix.neg_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc (toC Y)ᵀ, logInProof_158, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc (J (Fin g) ℂ) (toC Y), hJJ, neg_neg]
  refine ⟨(1 / 4 : ℂ) • (W * (matrixInProof_36 τ₀ * toC Y * matrixInProof_37 τ₀) * W), ⟨?_, ?_⟩, ?_⟩
  · show (_)ᵀ = _
    rw [transpose_smul, transpose_mul, transpose_mul, hWT, hLogLePow_14]
    simp only [Matrix.mul_assoc]
  · apply aEqB_46 h
    rw [toCEqStarRingEnd, starRingEndEqMatrix, Matrix.add_mul]
    simp only [xiImpl, Matrix.mul_assoc, matrixEqZero_54, Matrix.mul_zero, add_zero]
    have indepInProof_39 : matrixInProof_36 (grpOver τ₀) * matrixInProof_37 τ₀ = (2 * I) • y' := matrixEqOfReal τ₀
    rw [indepInProof_39]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hWyImpl, Matrix.mul_one, hIndepIdentity,
      smul_neg]
    rw [← neg_smul]
    have hc : -(2 * I * (1 / 4) * (2 * I)) = 1 := by
      ring_nf; rw [I_sq]; norm_num
    rw [hc, one_smul]
  · rintro s' ⟨-, hs'⟩
    have hMulMemAdjoin : matrixInProof_36 τ₀ * toC (complexOrderIsSymm τ₀ s') * matrixInProof_37 τ₀ = (4 : ℂ) • (y' * s' * y') := tEqSupport τ₀ s'
    rw [hs'] at hMulMemAdjoin
    rw [hMulMemAdjoin, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show W * (y' * s' * y') * W = W * y' * s' * (y' * W) by simp only [Matrix.mul_assoc], hWyImpl, hyWImpl,
      Matrix.one_mul, Matrix.mul_one]
    norm_num

end SiegelModularVarieties.TransposeNonsingInvMulRightApplyTheory
