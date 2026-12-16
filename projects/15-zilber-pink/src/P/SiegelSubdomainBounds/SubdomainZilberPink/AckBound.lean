import P.SiegelSubdomainBounds.SubdomainZilberPink.HImageDisjointAckConditionCondition

set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink.ClosedAppSubAppData
open Matrix Complex
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid arithmeticActionImpl den OfRealFromRowsCondition pNeEval ofRealIdentity)
variable {g : ℕ}

theorem ofRealIdentity_4 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem matrixEqOne_4 {n : Type} [DecidableEq n] : (1 : Matrix n n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
def ackBound (u : matrixSymplecticGroup g ℝ) (τ : Pt g) : Pt g := (u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂
theorem mvPolynomialIffEval (u : matrixSymplecticGroup g ℝ) (τ : Pt g) : u.map ofReal * fromRows τ (1 : Pt g) = fromRows (ackBound u τ) (ofRealToBlocks u τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (u.map ofReal)]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one]; rfl
theorem natDegreeIdentity (A B : Pt g) : fromCols A (1 : Pt g) * J (Fin g) ℂ * fromRows B (1 : Pt g) = B - A := by
  rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp [neg_add_eq_sub]
theorem equivPerm_3 {τ : Pt g} (h : τ.IsSymm) : τ - τᴴ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, h.apply i j, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact (sub_conj _).trans (by push_cast; ring)
theorem differentiableGtDet {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {A : E → Matrix n n ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  exact Differentiable.fun_sum fun σ _ x =>
    ((HasFDerivAt.finsetProd fun i _ => (h _ _ x).hasFDerivAt).differentiableAt).const_mul _

theorem sMemEval (l1 : SiegelModularVarieties.coefficientNormImpl) {u : matrixSymplecticGroup g ℝ} (hu : u ∈ symplecticGroup (Fin g) ℝ) {τ : Pt g} (h : τ ∈ pNeEval g) :
    IsUnit (ofRealToBlocks u τ).det ∧ elimPos_3 u τ ∈ pNeEval g ∧ ofRealIdentity (elimPos_3 u τ) = u * ofRealIdentity τ * u⁻¹ ∧
      ‖(ofRealToBlocks u τ).det‖ ^ 2 * ((elimPos_3 u τ).map im).det = (τ.map im).det := by
  obtain ⟨-, -, p, -, c⟩ := (l1 g).1 τ h
  have d := SymplecticGroup.symplectic_det hu
  have s := SymplecticGroup.mem_iff'.1 hu
  have lieLeNorm : u⁻¹.map ofReal * (u.map ofReal * fromRows τ (1 : Pt g)) = fromRows τ (1 : Pt g) := by
    rw [← Matrix.mul_assoc, ← ofRealIdentity_4, nonsing_inv_mul _ d, matrixEqOne_4, Matrix.one_mul]
  have e : (u * ofRealIdentity τ * u⁻¹).map ofReal * fromRows (ackBound u τ) (ofRealToBlocks u τ) = I • fromRows (ackBound u τ) (ofRealToBlocks u τ) := by
    rw [← mvPolynomialIffEval, ofRealIdentity_4, ofRealIdentity_4, Matrix.mul_assoc, lieLeNorm, Matrix.mul_assoc, (c _).2 rfl, Matrix.mul_smul]
  have p' : (-(J (Fin g) ℝ * (u * ofRealIdentity τ * u⁻¹))).PosDef := by
    convert p.conjTranspose_mul_mul_same (B := u⁻¹)
      (mulVec_injective_iff_isUnit.2 (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 d))) using 1
    have : u⁻¹ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * u := by
      nth_rewrite 1 [← s]
      rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ d, transpose_one, one_mul]
    rw [conjTranspose_eq_transpose_of_trivial, SiegelModularVarieties.matrixInProof_17, mul_neg, neg_mul, ← mul_assoc u⁻¹ᵀ, this]
    simp only [mul_assoc]
  generalize u * ofRealIdentity τ * u⁻¹ = Y at e p'
  have pyImpl : Y.toBlocks₂₁.PosDef := by
    convert p'.submatrix Sum.inl_injective using 1
    ext i j; simp [J, mul_apply, toBlocks₂₁, one_apply]
  have e2 : Y.toBlocks₂₁.map ofReal * ackBound u τ + Y.toBlocks₂₂.map ofReal * ofRealToBlocks u τ = I • ofRealToBlocks u τ := by
    rw [← fromBlocks_toBlocks (Y.map ofReal), fromBlocks_mul_fromRows] at e
    exact congrArg toRows₂ e
  obtain ⟨σ, e3Impl, e4⟩ : ∃ σ : Pt g, ackBound u τ = σ * ofRealToBlocks u τ ∧ σ.map im = Y.toBlocks₂₁⁻¹ :=
    ⟨I • Y.toBlocks₂₁⁻¹.map ofReal - (Y.toBlocks₂₁⁻¹ * Y.toBlocks₂₂).map ofReal, by
      rw [ofRealIdentity_4, sub_mul, smul_mul_assoc, ← mul_smul_comm, ← e2, mul_add, mul_assoc, add_sub_cancel_right, ← mul_assoc,
        ← ofRealIdentity_4, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 pyImpl.isUnit), matrixEqOne_4, one_mul], by ext; simp⟩
  have e5 : u.map ofReal * fromRows τ (1 : Pt g) = fromRows σ (1 : Pt g) * ofRealToBlocks u τ := by
    rw [mvPolynomialIffEval, fromRows_mul, one_mul, e3Impl]
  have q : IsUnit (ofRealToBlocks u τ).det := by
    rw [e5, ← Matrix.mul_assoc, mvPolynomialIffEval, fromRows_mul] at lieLeNorm
    exact isUnit_det_of_left_inverse (congrArg toRows₂ lieLeNorm)
  have q' := (isUnit_iff_isUnit_det _).2 q
  rw [show elimPos_3 u τ = σ from (congrArg (· * _) e3Impl).trans (mul_nonsing_inv_cancel_right _ _ q)]
  have k : ∀ A B Q : Pt g, fromCols A (1 : Pt g) * uᵀ.map ofReal = Q * fromCols B (1 : Pt g) →
      Q * (σ - B) * ofRealToBlocks u τ = τ - A := fun A B Q a => by
    rw [← natDegreeIdentity, ← natDegreeIdentity, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc, ← e5]
    nth_rewrite 2 [← map_J _ ofRealHom]
    rw [← s]
    erw [ofRealIdentity_4, ofRealIdentity_4, map_J _ ofRealHom]
    simp only [Matrix.mul_assoc]
  have traceEqMul_2 := k τᵀ σᵀ (ofRealToBlocks u τ)ᵀ (by
    simpa only [transpose_mul, transpose_fromRows, transpose_one, transpose_map] using congrArg transpose e5)
  have traceEqMul := k τᴴ σᴴ (ofRealToBlocks u τ)ᴴ (by
    have := congrArg conjTranspose e5
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
      show (u.map ofReal)ᴴ = uᵀ.map ofReal by ext; simp] at this)
  rw [h.1.eq, sub_self, q'.mul_left_eq_zero, ((isUnit_transpose _).2 q').mul_right_eq_zero, sub_eq_zero] at traceEqMul_2
  have hσ : σ ∈ pNeEval g := ⟨traceEqMul_2.symm, e4 ▸ pyImpl.inv⟩
  refine ⟨q, hσ, ((((l1 g).1 σ hσ).2.2.2.2 _).1 ?_).symm, ?_⟩
  · rw [← mvPolynomialIffEval, e5, ← Matrix.mul_assoc, ← Matrix.smul_mul] at e
    exact (mul_nonsing_inv_cancel_right _ _ q).symm.trans (by rw [e, mul_nonsing_inv_cancel_right _ _ q])
  · rw [equivPerm_3 h.1, equivPerm_3 hσ.1, mul_smul_comm, smul_mul_assoc] at traceEqMul
    have := congrArg det (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) traceEqMul)
    rw [det_mul, det_mul, det_conjTranspose, mul_right_comm, star_def, conj_mul'] at this
    erw [← ofRealHom.map_det, ← ofRealHom.map_det] at this
    exact ofReal_injective (by push_cast; exact this)

theorem matrixIdentity_107 (l1 : SiegelModularVarieties.coefficientNormImpl) : SubringCoreConditionCondition := by
  refine fun g => ⟨fun δ τ => ?_, fun δ => ?_, fun τ => ?_, fun u hu => ?_⟩
  · have : (matrixInProof_65 δ).map ofReal = δ.1.map (Int.cast : ℤ → ℂ) := by ext; simp [matrixInProof_65]
    simp only [elimPos_3, ofRealToBlocks, this]
    exact ⟨rfl, rfl⟩
  · have := congrArg (·.map (Int.castRingHom ℝ)) (SymplecticGroup.mem_iff'.1 δ.2)
    simp only [Matrix.map_mul, map_J] at this
    exact SymplecticGroup.mem_iff'.2 this
  · have := mvPolynomialIffEval 1 τ
    rw [matrixEqOne_4, Matrix.one_mul, fromRows_ext_iff] at this
    change ackBound 1 τ * _ = _
    rw [← this.1, ← this.2, inv_one, mul_one]
  have a : ∀ A B : Pt g, ∀ i j, Differentiable ℂ fun x : Fin g → Fin g → ℂ => (A * Matrix.of x + B) i j := fun A B i j => by
    simp only [Matrix.add_apply, mul_apply, of_apply]
    fun_prop
  have b : Differentiable ℂ fun x : Fin g → Fin g → ℂ => (ofRealToBlocks u (Matrix.of x)).det := differentiableGtDet (a _ _)
  refine ⟨b.differentiableOn, fun p q => ?_, fun τ h => ?_⟩
  · simp only [OpensDifferentiableAtToMulData, elimPos_3, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_apply (N := _ • _), Matrix.smul_apply, adjugate_apply,
      smul_eq_mul]
    refine DifferentiableOn.fun_sum fun k _ => (a _ _ _ _).differentiableOn.mul (.mul
      (b.differentiableOn.inv fun x h => (sMemEval l1 hu h).1.ne_zero) (Differentiable.differentiableOn ?_))
    refine differentiableGtDet fun i j => ?_
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, a _ _ _ _]
  · obtain ⟨q, c1, c2, c3Impl⟩ := sMemEval l1 hu h
    refine ⟨c1, c2, c3Impl, fun v _ => ?_⟩
    have := mvPolynomialIffEval (v * u) τ
    rw [ofRealIdentity_4, Matrix.mul_assoc, mvPolynomialIffEval, ← nonsing_inv_mul_cancel_right _ (ackBound u τ) q] at this
    nth_rewrite 3 [← one_mul (ofRealToBlocks u τ)] at this
    rw [← fromRows_mul, ← Matrix.mul_assoc, mvPolynomialIffEval, fromRows_mul, fromRows_ext_iff] at this
    refine ⟨?_, this.2.symm⟩
    change ackBound _ _ * _ = ackBound _ _ * _
    rw [← this.1, ← this.2, Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ q]
    rfl

end SubdomainZilberPink.ClosedAppSubAppData
