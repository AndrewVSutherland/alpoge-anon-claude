import P.PureShimuraVarieties.RootsAndWeights.StarOneStar

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MinusculeWeights.S
open Matrix Complex PureShimura.L PureShimura.LT.M
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 subgroupInProof_4)
open InvariantKernel (matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition)
open LT.A (valuationSubringArithmeticAction valuationSubringInProof)
open Top.U (subIffIdeal mvPolynomialInProof_5)
variable {D : Dt} {J : MatrixMvPolynomialCondition D.n ℝ} {E : dualNumber} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : valuationSubringArithmeticAction → ι → ℤ}
  {𝔪 : Submodule ℂ (PrimrecConstCondition ι)} {ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ}
  {z : FlipCondition m ℝ} {n : valuationSubringArithmeticAction → ℤ} {K : SchemeBranchSmoothCurveIntegralData E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : valuationSubringArithmeticAction → PrimrecConstCondition ι} {c : FlipCondition m ℂ}

theorem powBoundOneBound_6 (M : AlgebraicNumbersMatrixIntermediate J E h ν 𝔪 ρ β ϱ ψ a z n) {G G' : PrimrecConstCondition ι} (o : SingleSubmoduleCondition E h ν 𝔪 G G') (R : subringInProof_27 D J E h ν 𝔪 (cjImpl ρ G G')) :
    AlgebraicNumbersMatrixIntermediate J E h ν 𝔪 (cjImpl ρ G G') (G' * β) ϱ ψ a z n := by
  obtain ⟨K, γ, α, δ, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2⟩ := M.fr
  obtain ⟨i, oneMemPow, powBoundInProof, oneBound⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  refine ⟨⟨R, M.algebraMapEqSingle.2⟩, ⟨K, γ * G, α, δ, mulMemE powBoundInProof b1Impl, mulMemE b2Impl oneMemPow, fun t u => ?_, ?_, ?_, ?_, phiInProof_2⟩, fun j => ?_, fun σ =>
    ⟨(M.pMemZeroLocus σ).1.imp fun c e => ?_, ?_⟩, M.isKillingDistinct⟩
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), b3Impl]
    split_ifs with d
    · rw [d, one_mul, zeroEqMatrixEq, zeroEqMatrixEq, ← map_mul, i', map_one]
    · simp
  · rwa [Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · have : G'ᴴ * diagonal (δ • h) * G' = diagonal (δ • h) := by
      rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
      conv_lhs => rw [← oneBound, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul, mul_assoc _ G, i, conjTranspose_one, one_mul, mul_one]
    rwa [conjTranspose_mul, Matrix.mul_assoc βᴴ, ← Matrix.mul_assoc _ G', Matrix.mul_assoc βᴴ, this]
  · rw [subringInProof_35, Matrix.mul_assoc, phiInProof]; simp
  · rw [subringInProof_35, Matrix.mul_assoc, M.matrixZMod j, show cjImpl ρ G G' _ = G' * (ρ (Pi.single j 1) * G) from rfl, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · rw [Matrix.map_mul, Matrix.mul_assoc, e, Matrix.mul_smul]
  · have u : G' * ringHomEqSupport (ν σ) = ringHomEqSupport (ν σ) * G' := by
      linear_combination (norm := noncomm_ring) i' * ringHomEqSupport (ν σ) * G' - G' * ringHomEqSupport (ν σ) * i - G' * o.mvPolynomialNeAeval σ * G'
    rw [Matrix.map_mul, Matrix.mul_assoc, (M.pMemZeroLocus σ).2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    ext p q
    have := congrArg σ (congrFun₂ u p q)
    simp only [ringHomEqSupport, ← diagonal_smul, mul_diagonal, diagonal_mul, map_mul, map_intCast, map_apply, Pi.smul_apply,
      smul_eq_mul] at this ⊢
    push_cast
    linear_combination -2 * I * this
theorem adjoinMembership_28 (R : subringInProof_27 D J E h ν 𝔪 ρ) (K : SchemeBranchSmoothCurveIntegralData E) {ω ω' : FlipCondition D.n ℚ} {f f' : ℂ} (b : ∀ x, ρ (matrixInProof_8 ω *ᵥ x) = f • ρ x)
    (b' : ∀ x, ρ (matrixInProof_8 ω' *ᵥ x) = f' • ρ x) (u : f ∈ E) (u' : f' ∈ E) (e : ∀ σ τ : valuationSubringArithmeticAction, σ f = τ f → σ f' = τ f') :
    ω' ∈ Algebra.adjoin ℚ {ω} := by
  obtain ⟨p, k⟩ := mvPolynomialEqEval_4 fun t u => e (K.s t) (K.s u)
  refine algebraMapIdentity_4 (p := p) (ext_iff_mulVec.2 fun x => xEqY_61 R fun σ => show natDegreeNeEval_2 ρ σ (matrixInProof_8 ω' *ᵥ x) = natDegreeNeEval_2 ρ σ (p.aeval (matrixInProof_8 ω) *ᵥ x) from ?_)
  obtain ⟨t, d⟩ := K.evalEqFderiv σ
  rw [natDegreeNeEval_2, matrixIdentity_169, b', zeroEq, d _ u', ← k, ← d _ u, ← natDegreeNeEval_2]
  clear k
  induction p using Polynomial.induction_on generalizing x with
  | C w => rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, natDegreeNeEval_2, natDegreeNeEval_2, mapMulApplySymmApplyEq, map_smul, zeroEq,
      σ.apply_symm_apply, Polynomial.eval_C]
  | add p q v w => rw [Polynomial.eval_add, add_smul, v, w, map_add, add_mulVec]; simp only [singleIdentity_55, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  | monomial j w v => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mulVec_mulVec, ← v, natDegreeNeEval_2, natDegreeNeEval_2, matrixIdentity_169, b, zeroEq,
      smul_smul, Polynomial.eval_mul_X]
theorem subfieldMem (cenImpl : SubmoduleValuationSubringCondition) (cut : SubringContainsSpecialLinear) : MatrixZModSubDepCondition := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M => by
  obtain ⟨K, γ, α, δ, k⟩ := subfieldInProof_5 M
  have R := M.algebraMapEqSingle.1
  have s := R.mem.2.1.2.2
  have := R.mem.2.1.1
  have := notIsEmptyIffMem R
  obtain ⟨w, castIdentity⟩ := k.castIdentity
  obtain ⟨-, c1, c2⟩ := cenImpl D J E ι h ν 𝔪 ρ R
  obtain ⟨ω, oneMemPow, powBoundInProof⟩ := c2 _ (mul_mem k.al.1 k.al.1) (by rw [star_mul', k.al.2, neg_mul_neg])
  have mulBoundInProof : ∀ σ, grpOver σ α = -σ α := fun σ => (s σ α k.al.1).2.symm.trans (by rw [k.al.2, map_neg])
  refine ⟨fun G G' o => powBoundOneBound_6 M o ((cut D J E ι h ν 𝔪 ρ R).1 G G' o), fun _ => k.f.mulIdentity_172, fun i j => ⟨injectiveMatrix_9 ?_, injectiveMatrix_9 ?_, injectiveMatrix_9 ?_⟩,
    ⟨injectiveMatrix_9 ?_, fun d => ?_, injectiveMatrix_9 ?_, (k.f.mvPolynomialEqCoeff_3 k.al.1 k.pr k.matrixInProof_10).1, injectiveMatrix_5 ?_, ?_, ω, oneMemPow, fun i => injectiveMatrix_9 ?_, fun ω' o => ?_⟩,
    fun d => ?_, fun c u v => ?_, k.f.expPosDef ((matrixIdentity_55 ψ).trans k.psImpl) k.sd k.qjImpl k.sg⟩
  · rw [matrixIdentity_331, ofRealIdentity_7, ofRealIdentity_7, matrixIdentity_420, ← singleEqMatrix_5, ← singleEqMatrix_5, ← k.lieSub]
    exact congrArg _ (funext fun l => (singleIdentity_36 i j l).trans (Rat.cast_intCast _).symm)
  · rw [matrixIdentity_460, ofRealIdentity_7, ofRealIdentity_7, matrixIdentity_576, matrixEqZero_113, ← singleEqMatrix_5, k.equivPerm_3]
  · rw [ofRealIdentity_7, ofRealIdentity_7, ← singleEqMatrix_5, k.aevalEqPolynomial_2 k.matrixInProof_10 (k.matrixInProof_4 _)]
  · rw [show matrixInProof_8 ψᵀ = (matrixInProof_8 ψ)ᴴ from Matrix.ext fun _ _ => (star_ratCast _).symm, show matrixInProof_8 (-ψ) = -matrixInProof_8 ψ from
      Matrix.map_neg _ Rat.cast_neg _, k.psImpl, subalgebraIdentity_10, ← add_eq_zero_iff_eq_neg, subalgebraIdentity_9]
    simp only [subalgebraInProof_3, diagonal_conjTranspose, diagonal_add, Pi.star_apply, k.sd, neg_add_cancel, diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul, Finset.sum_const_zero]
  · have := congrArg det (k.f.subalgebraEqOne_2 (X := fun σ => diagonal fun p => (σ (δ * h p))⁻¹) (Y := fun σ => diagonal fun p => σ (δ * h p))
      fun σ => by simp only [diagonal_mul_diagonal, inv_mul_cancel₀ (k.finrankStrictBound σ _), diagonal_one])
    rw [← k.psImpl, det_mul, show (matrixInProof_8 ψ).det = _ from ((Rat.castHom ℂ).map_det ψ).symm, d] at this
    simp at this
  · rw [matrixIdentity_460, ofRealIdentity_7, ofRealIdentity_7, matrixIdentity_576, matrixEqZero_113, k.psImpl]
    exact subalgebraEqZero_3 k.matrixInProof_10 fun σ => by simp [mulBoundInProof]
  · rw [map_add, map_mul, map_mul, subalgebraInProof_53, matrixIdentity_55, map_zero, k.psImpl]
    exact subalgebraEqZero_3 castIdentity fun σ => by
      rw [k.f.isNonarchimedeanIff castIdentity σ, show (((I * w σ) • (1 : PrimrecConstCondition ι)).map star)ᵀ = _ from conjTranspose_smul (I * w σ) (1 : PrimrecConstCondition ι)]; simp
  · obtain ⟨p, e⟩ := k.f.starRingEndEqPadicAlgCl k.pr k.matrixInProof_10 castIdentity fun t => ⟨_, rfl⟩
    exact algebraMapIdentity_4 (p := p) (e.trans (congrArg (p.aeval ·) (matrixIdentity_55 a).symm))
  · rw [matrixIdentity_420, ofRealIdentity_7, ofRealIdentity_7, ← singleEqMatrix_5]
    refine k.f.ext (k.matrixInProof_4 _) ((k.matrixInProof_10.mul k.matrixInProof_10).mul (k.matrixInProof_4 _)) fun σ => ?_
    rw [show (subIffIdeal ℂ fun l => ω l i) = matrixInProof_8 ω *ᵥ Pi.single i 1 from (mulVec_single_one (matrixInProof_8 ω) i).symm, natDegreeNeEval_2, natDegreeNeEval_2, matrixIdentity_169, powBoundInProof, zeroEq]
    simp [smul_smul]
  · obtain ⟨f, f1, f2, f3Impl⟩ := c1 ω' o
    refine adjoinMembership_28 R K powBoundInProof f3Impl (mul_mem k.al.1 k.al.1) f1 fun σ τ e => ?_
    rw [map_mul, map_mul, mul_self_eq_mul_self_iff, ← mulBoundInProof] at e
    exact e.elim (k.pr _ _ · f f1) fun e => (k.pr _ _ e f f1).trans ((s τ f f1).2.symm.trans (congrArg τ f2))
  · obtain ⟨b, b1Impl, b2Impl⟩ := R.mem.2.1.2.1
    have : α = 0 := (smul_eq_zero.1 (k.f.inj k.matrixInProof_10 .aevalIff ((congrArg matrixInProof_8 d).trans matrixEqZero_113) (.refl ℂ))).resolve_right one_ne_zero
    exact b2Impl (conj_eq_iff_im.1 (k.pr starRingAut (.refl ℂ) (by simp [this]) b b1Impl))
  · obtain ⟨X, q⟩ := k.isAdicCompleteIdeal (c := matrixInProof_8 c) (by rw [← ofRealIdentity_7, u, ofRealIdentity_7])
    obtain ⟨p, e⟩ := k.f.starRingEndEqPadicAlgCl k.pr k.matrixInProof_10 q fun t => k.subringInProof_42 q (fun x => by
      simp only [matrixZModIdentity, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← ofRealIdentity_7, v]) _
    exact algebraMapIdentity_4 e
end PureShimura.MinusculeWeights.S
