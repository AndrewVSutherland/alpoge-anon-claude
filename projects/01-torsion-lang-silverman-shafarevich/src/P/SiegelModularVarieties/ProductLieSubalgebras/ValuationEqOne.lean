import P.SiegelModularVarieties.AnalyticDiscs.SymVecMulVec
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
variable {g : ℕ}

theorem castMatrixIdentity_3 (γ δ : submoduleAddSubmonoid g) : castMatrix ℝ (γ * δ) = castMatrix ℝ γ * castMatrix ℝ δ := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem castMatrixEqOne_3 : castMatrix ℝ (1 : submoduleAddSubmonoid g) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem castMatrixIdentity_8 (γ : submoduleAddSubmonoid g) : (castMatrix ℝ γ)ᵀ * J (Fin g) ℝ * castMatrix ℝ γ = J (Fin g) ℝ := by
  have hm : ∀ a b : matrixSymplecticGroup g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have hJImpl : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  unfold castMatrix
  rw [← hJImpl, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]

theorem aevalIdentityIdentity_37 (l2Impl : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) (τ : Pt g) (hτ : τ ∈ pNeEval g) (x : idealMvPowerSeries_2 g → ℝ) :
    aevalIdentity_28 (arithmeticActionImpl γ.1 τ) (castMatrix ℝ γ *ᵥ x) = aevalIdentity_28 τ x := by
  have e0 : toR (derivationInProof γ.1) = castMatrix ℝ γ := by ext i j; simp [toR, derivationInProof, castMatrix]
  have e1 : castMatrix ℝ γ⁻¹ * castMatrix ℝ γ = 1 := by rw [← castMatrixIdentity_3, inv_mul_cancel, castMatrixEqOne_3]
  have e := (((l2Impl g).2.2.2 _ ((l2Impl g).2.1 γ).1).2 τ hτ).2.1
  rw [← (l2Impl g).1, e0, inv_eq_left_inv e1] at e
  have e3Impl : (castMatrix ℝ γ)ᵀ * (matrixInProof_17 (arithmeticActionImpl γ.1 τ) * castMatrix ℝ γ) = matrixInProof_17 τ := by
    unfold matrixInProof_17
    rw [e]
    calc _ = -((castMatrix ℝ γ)ᵀ * J (Fin g) ℝ * castMatrix ℝ γ * ofRealIdentity τ * (castMatrix ℝ γ⁻¹ * castMatrix ℝ γ)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = _ := by rw [e1, castMatrixIdentity_8, Matrix.mul_one]
  unfold aevalIdentity_28
  rw [← e3Impl, mulVec_mulVec, ← mulVec_mulVec x (castMatrix ℝ γ)ᵀ, dotProduct_mulVec x, vecMul_transpose]

theorem isHermitianPosSemidef {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) (B : ℝ)
    (h : ∀ i, Q i i ≤ B) : Bd B Q := by
  intro i j
  have hs : Q j i = Q i j := by simpa using hQ.isHermitian.apply i j
  have h1 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, hs] at h1 h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h i, h j]

theorem matrixMulApply_5 (B : ℝ) (A : matrixSymplecticGroup g ℝ) (h : Bd B A) : Bd B (J (Fin g) ℝ * A) := by
  rintro (i | i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inr i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inl i) j

theorem matrixMulApply_19 (B : ℝ) (A : matrixSymplecticGroup g ℝ) (h : Bd B A) : Bd B (A * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inr j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inl j)

theorem aevalIdentityEqMatrix_2 (τ : Pt g) (i : idealMvPowerSeries_2 g) : aevalIdentity_28 τ (Pi.single i 1) = matrixInProof_17 τ i i := by simp [aevalIdentity_28]

theorem aevalIdentityLeB (τ : Pt g) (B : ℝ) (h : Bd B (ofRealIdentity τ)) (i : idealMvPowerSeries_2 g) : aevalIdentity_28 τ (Pi.single i 1) ≤ B := by
  rw [aevalIdentityEqMatrix_2]
  exact (neg_le_abs _).trans (matrixMulApply_5 B _ h i i)

theorem aevalIdentityPos_2 (l1 : coefficientNormImpl) (τ : Pt g) (hτ : τ ∈ pNeEval g) (B : ℝ) (h : Bd B (ofRealIdentity τ)) (y : idealMvPowerSeries_2 g → ℝ) (i : idealMvPowerSeries_2 g) :
    0 < B ∧ y i ^ 2 ≤ B * aevalIdentity_28 τ y := by
  obtain ⟨h1, -, hP, -⟩ := (l1 g).1 τ hτ
  have hB : 0 < B := lt_of_lt_of_le (by rw [aevalIdentityEqMatrix_2]; exact hP.diag_pos) (aevalIdentityLeB τ B h i)
  have e : matrixInProof_17 τ * -(ofRealIdentity τ * J (Fin g) ℝ) = 1 := by
    unfold matrixInProof_17
    rw [neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (ofRealIdentity τ), h1, neg_one_mul, Matrix.mul_neg, J_squared, neg_neg]
  have e0 : matrixInProof_17 τ *ᵥ (-(ofRealIdentity τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) = Pi.single i 1 := by rw [mulVec_mulVec, e, one_mulVec]
  have hz : (-(ofRealIdentity τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) i ≤ B := by
    rw [mulVec_single_one]
    exact (neg_le_abs _).trans (matrixMulApply_19 B _ h i i)
  generalize -(ofRealIdentity τ * J (Fin g) ℝ) *ᵥ Pi.single i 1 = z at e0 hz
  have hs : (matrixInProof_17 τ)ᵀ = matrixInProof_17 τ := by simpa using hP.isHermitian.eq
  have e2 : z ⬝ᵥ matrixInProof_17 τ *ᵥ y = y i := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]; simp
  have e3Impl := hP.posSemidef.dotProduct_mulVec_nonneg (B • y - y i • z)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_single, mul_one, Pi.sub_apply, Pi.smul_apply] at e3Impl
  refine ⟨hB, le_of_mul_le_mul_left ?_ hB⟩
  unfold aevalIdentity_28
  nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (y i))]

theorem singleMulLeMulOfNonnegLeft (l1 : coefficientNormImpl) (τ τ' : Pt g) (hτ' : τ' ∈ pNeEval g) (B μ : ℝ) (A : matrixSymplecticGroup g ℝ) (hμ : 0 ≤ μ) (h : Bd B (ofRealIdentity τ))
    (h' : Bd B (ofRealIdentity τ')) (hA : ∀ x, aevalIdentity_28 τ' (A *ᵥ x) ≤ μ ^ 2 * aevalIdentity_28 τ x) (C : ℝ) (hC : 1 ≤ C) : Bd (C * B * μ) A := by
  intro i j
  obtain ⟨hB, h1⟩ := aevalIdentityPos_2 l1 τ' hτ' B h' (A *ᵥ Pi.single j 1) i
  have h2 := (hA (Pi.single j 1)).trans (mul_le_mul_of_nonneg_left (aevalIdentityLeB τ B h j) (sq_nonneg μ))
  have h3 : A i j ^ 2 ≤ (B * μ) ^ 2 := by
    have e : (A *ᵥ Pi.single j 1) i = A i j := by simp
    rw [e] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hB.le]
  have h4 := abs_le_of_sq_le_sq' h3 (by positivity)
  have h5 : B * μ ≤ C * B * μ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC
  rw [Real.norm_eq_abs]
  exact (abs_le.2 h4).trans h5

theorem leTransInr (τ : Pt g) (hτ : τ ∈ pNeEval g) (B : ℝ) (hB : 1 ≤ B) (h : Bd B (ofRealIdentity τ)) : Bd ((g + 1) * B ^ 2) τ := by
  have hY : Bd B (τ.map im) := by
    refine isHermitianPosSemidef _ hτ.2 B fun i => le_trans ?_ (aevalIdentityLeB τ B h (.inr i))
    have e : (Pi.single (.inr i) 1 : idealMvPowerSeries_2 g → ℝ) = Sum.elim (0 : Fin g → ℝ) (Pi.single i 1) := by
      ext (j | j) <;> simp [Pi.single_apply]
    have := hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg (0 - τ.map re *ᵥ Pi.single i 1)
    rw [star_trivial] at this
    rw [e, aevalIdentityEqAdd τ hτ.1]
    refine le_add_of_nonneg_of_le this (le_of_eq ?_)
    simp
  intro i j
  have e : τ.map re = τ.map re * (τ.map im)⁻¹ * τ.map im := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hτ.2.det_pos.ne'.isUnit, Matrix.mul_one]
  have hX : |(τ i j).re| ≤ g * B ^ 2 := by
    have e1 : (τ i j).re = ∑ k, (τ.map re * (τ.map im)⁻¹) i k * τ.map im k j := congrFun (congrFun e i) j
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ 2) fun k _ => ?_).trans (by simp))
    rw [abs_mul, sq]
    exact mul_le_mul (h (.inl i) (.inl k)) (hY k j) (abs_nonneg _) (by linarith)
  have hY' : |(τ i j).im| ≤ B := hY i j
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  nlinarith

theorem valuationEqOne_5 : CoefficientNormAnalyticOnNhd := by
  intro l1 l2Impl g
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ pNeEval g, ∀ x, 0 ≤ aevalIdentity_28 τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : submoduleAddSubmonoid g) (x : idealMvPowerSeries_2 g → ℝ), castMatrix ℝ γ *ᵥ (castMatrix ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← castMatrixIdentity_3, mul_inv_cancel, castMatrixEqOne_3, one_mulVec]
  have hZImpl : ∀ (γ : submoduleAddSubmonoid g) (B : ℝ), Bd B (castMatrix ℝ γ) → Bd B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, hC, fun τ hτ => ⟨fun γ x => aevalIdentityIdentity_37 l2Impl γ τ hτ x, leTransInr τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => singleMulLeMulOfNonnegLeft l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' hEImpl x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨hZImpl _ _ ?_, hZImpl _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (hEImpl x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (hEImpl x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change aevalIdentity_28 _ _ ≤ κ * aevalIdentity_28 _ _ ∧ aevalIdentity_28 _ _ ≤ κ * aevalIdentity_28 _ _
    rw [← hx γ x, aevalIdentityIdentity_37 l2Impl γ τ hτ, aevalIdentityIdentity_37 l2Impl γ τ' hτ']
    exact hE _
  · have e : ofRealIdentity τ' = J (Fin g) ℝ * matrixInProof_17 τ' := by
      unfold matrixInProof_17
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine matrixMulApply_5 _ _ (isHermitianPosSemidef _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← aevalIdentityEqMatrix_2]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (aevalIdentityLeB τ B h i) (by linarith))
  · refine singleMulLeMulOfNonnegLeft l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : aevalIdentity_28 τ _ ≤ κ * aevalIdentity_28 τ' _ := (hE (castMatrix ℝ γ *ᵥ x)).2
    rw [e, aevalIdentityIdentity_37 l2Impl γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine singleMulLeMulOfNonnegLeft l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← aevalIdentityIdentity_37 l2Impl γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))

end SiegelModularVarieties.GaloisOrbitLemmas
