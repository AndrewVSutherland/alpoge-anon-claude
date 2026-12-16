import P.PureShimuraVarieties.RootsAndWeights.StarOneStar
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec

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

open NormedSpace in
theorem expIdentity_192 {k : ℕ} {L : LieLattice k} {J y : MatrixMvPolynomialCondition k ℝ} {t : FlipCondition k ℝ} (hJImpl : J ∈ pts L) (hy : y ∈ hermitianDomain L J) (b : MvPolynomialIsHomogeneousCondition L t) (s : t * t = 1)
    (u : t *ᵥ J = J) (v : t *ᵥ y = y) : ∃ Y, t *ᵥ Y = Y ∧ y = exp (ad L ℝ Y) *ᵥ J := by
  obtain ⟨Y, p, -, rfl⟩ := (lieInProof_3 _ L J hJImpl).2.2.2.2.2.1 y hy
  replace p : PureShimura.L.PpImpl L J Y := by
    replace p : (1 + ad L ℝ J ^ 2) *ᵥ Y = 0 := p
    rw [PureShimura.L.PpImpl, matrixInProof_21, add_mulVec, smul_mulVec, eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans p), one_mulVec]
    module
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef hJImpl) (p.sym hJImpl)
  have k : ∀ x, t *ᵥ x = x → Commute t (matrixInProof_21 L x) := fun x e => by
    have := b.matrixInProof_21 s (y := x)
    rw [e] at this
    exact ((congrArg (· * t) this).trans (by rw [mul_assoc, s, mul_one])).symm
  have q := (k _ u).mul_right (k _ v)
  rw [p.sNeMass hJImpl rfl, (expIdentity_7 c).2, ← map_mul] at q
  have i : Set.InjOn (Real.exp ∘ Neg.neg * Real.exp ∘ Neg.neg) c.s := fun x _ y _ e =>
    neg_injective (Real.exp_injective ((mul_self_inj (Real.exp_pos _).le (Real.exp_pos _).le).1 e))
  have w : Commute t (ad L ℝ Y) := by
    rw [← c.id, c.ext id (Polynomial.aeval _ (Lagrange.interpolate c.s _ id)) fun x m => by
      rw [Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval, Lagrange.eval_interpolate_at_node _ i m],
      ← Polynomial.aeval_algHom_apply]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton ℝ _) q
  exact ⟨Y, injectiveLieAlgebra hJImpl (by rw [b.singleIdentity_3 s, w.eq, mul_assoc, s, mul_one]), rfl⟩
theorem mulEqAdd_49 (R : subringInProof_27 D J E h ν 𝔪 ρ) {U t} (A : AdImpl ρ (fderivEqAdd U) t) : t * t = 1 := ext_iff_mulVec.2 fun x => xEqY_63 R (by
  rw [← mulVec_mulVec, ← matrixIdentity_601, ← matrixIdentity_601, one_mulVec, ← mul_one (ρ _), ← mulEqOne_89 U, ← mul_assoc, A, mul_assoc, A, ← mul_assoc, mulEqOne_89,
    one_mul])
theorem mulIdentity_978 {U t x} (A : AdImpl ρ (fderivEqAdd U) t) (e : matrixInProof_8 t *ᵥ x = x) (σ : valuationSubringArithmeticAction) : ρ (σ ∘ x) * inlGtInr U = inlGtInr U * ρ (σ ∘ x) :=
  mulIff_17.1 (by rw [← A, ← matrixIdentity_169, e])
open NormedSpace in
theorem submoduleCanonicalHeights : SubringSubsemiringDepCondition := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M submoduleInProof_681 U t e N N' lv A iso fromRowsEqMul r cp mapDomainEqDegree tr => by
  obtain ⟨K, γ, α, δ, k⟩ := subfieldInProof_5 M
  have R := M.algebraMapEqSingle.1
  have q := matrixGt_27 r
  have s := mulEqAdd_49 R A
  obtain ⟨e1, e2, e3Impl⟩ := k.mulIdentity_351 r
  have fx : ∀ x, matrixInProof_8 t *ᵥ x = x → matrixZModIdentity ϱ x * matrixInProof_8 e = matrixInProof_8 e * matrixZModIdentity ϱ x := fun x u => k.f.ext ((k.matrixInProof_4 x).mul q) (q.mul (k.matrixInProof_4 x)) fun σ => by
    simpa only [map_mul, diagonalIdentityApplyIteEq] using! congrArg (mvPolynomialIdentity_20 σ) (mulIdentity_978 A u σ.symm)
  refine ⟨⟨e1, e2, e3Impl, fun x => ⟨fun u => injectiveMatrix_9 ?_, fun u => xEqY_63 R ?_⟩⟩, fun c u v => injectiveMatrix_9 ?_, fun y hy ty => ?_⟩
  · rw [ofRealIdentity_7, ofRealIdentity_7, matrixIdentity_420, fx _ (by rw [matrixIdentity_601, u])]
  · have : ρ (subIffIdeal ℂ x) * inlGtInr U = inlGtInr U * ρ (subIffIdeal ℂ x) :=
      k.f.inj ((k.matrixInProof_4 (subIffIdeal ℂ x)).mul q) (q.mul (k.matrixInProof_4 (subIffIdeal ℂ x))) (by rw [← matrixIdentity_420, ← ofRealIdentity_7, u, ofRealIdentity_7]) (.refl ℂ)
    rw [← matrixIdentity_601, ← mul_one (ρ _), ← mulEqOne_89 U, ← mul_assoc, A, ← mulIff_17.2 this, mul_assoc, mulEqOne_89, mul_one]
  · obtain ⟨X, w⟩ := k.isAdicCompleteIdeal (c := matrixInProof_8 c) (by rw [← ofRealIdentity_7, u, ofRealIdentity_7])
    have w' := Q.totalDegreeEqAeval (w (.refl ℂ))
    rw [ofRealIdentity_7, ofRealIdentity_7]
    refine k.f.ext (w'.mul q) (q.mul w') fun σ => ?_
    rw [← diagonalIdentityApplyIteEq σ U, zeroEqMatrixEq, ← map_mul, ← map_mul]
    refine congrArg _ (cp _ fun Y y b => smul_right_injective _ (two_ne_zero' ℂ) ?_)
    obtain ⟨x, rfl, -⟩ := R.lift Y y
    have g : (2 : ℂ) • ρ x = ∑ l, x l • ρ (subIffIdeal ℂ ((1 + t) *ᵥ Pi.single l 1)) := by
      simp only [← matrixIdentity_601, singleIdentity_62]
      refine Eq.trans ?_ (singleIdentity_20 (ρ ∘ₗ (matrixInProof_8 (1 + t)).mulVecLin) x)
      rw [LinearMap.comp_apply, mulVecLin_apply, matrixIdentity_460, show matrixInProof_8 (1 : FlipCondition D.n ℚ) = 1 from Top.U.mvPolynomialEqOne, add_mulVec, one_mulVec,
        map_add, ← mul_one (ρ (_ *ᵥ x)), ← mulEqOne_89 U, ← mul_assoc, A, ← mulIff_17.2 b, mul_assoc, mulEqOne_89, mul_one, two_smul]
    simp only [← mul_smul_comm _ (X _), ← smul_mul_assoc _ (ρ x), g, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    have y := k.matrixInProof_4 (subIffIdeal ℂ ((1 + t) *ᵥ Pi.single l 1))
    exact congrArg _ (k.f.inj (w.mul y) (y.mul w) (by
      rw [← matrixIdentity_420, ← ofRealIdentity_7, v _ (by rw [mulVec_mulVec, mul_add, s, mul_one, add_comm]), ofRealIdentity_7]) (.refl ℂ) :)
  have hJImpl : J ∈ pts D.L := connectedComponentIn_subset _ _ R.mem.1
  have ht : MvPolynomialIsHomogeneousCondition D.L (matrixInProof_6 t) := Top.U.SubalgebraMatrixCondition_2.ofRealIdentity_3 ℝ iso.2.2.1
  obtain ⟨Y, algebraMapTrace, rfl⟩ := expIdentity_192 hJImpl ((connectedComponentIn_eq R.mem.1).le hy) ht
    ((Top.U.mvPolynomialIdentity_15 t t).symm.trans (s ▸ Top.U.mvPolynomialEqOne)) fromRowsEqMul ty
  obtain ⟨φ, hφ⟩ : ∃ φ : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] FlipCondition m ℝ, ∀ x, ∑ l, x l • matrixInProof_6 (ϱ l) = φ x :=
    ⟨Fintype.linearCombination ℝ fun l => matrixInProof_6 (ϱ l), fun _ => rfl⟩
  have p : ∀ x, matrixInProof_12 (φ x) = matrixZModIdentity ϱ (comapIdentity x) := fun x => by rw [← hφ, elimGt_2]
  have ringHomEqMatrix : ∀ x, aevalIff_2 t x = x → φ x * matrixInProof_6 e = matrixInProof_6 e * φ x := fun x u => injectiveMatrix_5 (by
    rw [map_mul, map_mul, p, matrixIdentity_55, fx _ (by rw [← comapIdentityEqMatrix, u])])
  have g1 := expIdentity_149 φ (A := ad D.L ℝ Y) (δ := φ Y) fun x => injectiveMatrix_5 (by
    rw [map_sub, map_mul, map_mul, p, p, p, comapIdentityEqOfReal, ← comapIdentityEqOfRealHom, k.lieSub])
  have g2 := expIdentity_16 (ringHomEqMatrix Y algebraMapTrace).symm
  obtain ⟨w, castIdentity⟩ := k.castIdentity
  have continuousLinearMapInProof := expIdentity_16 (injectiveMatrix_5 (by rw [map_mul, map_mul, p, k.aevalEqPolynomial_2 castIdentity (k.matrixInProof_4 _)]) : z * φ Y = φ Y * z)
  have subgroupInProof_2 := expIdentity_16 (injectiveMatrix_5 (by rw [map_mul, map_mul, subalgebraInProof_53, map_neg, p, matrixIdentity_55, transpose_neg, neg_mul,
    eq_neg_of_add_eq_zero_right (k.equivPerm_3 _)]) : matrixInProof_6 ψ * φ Y = (-φ Y)ᵀ * matrixInProof_6 ψ)
  have decayLog := expEqOne_2 (φ Y)
  have liftExistsNatGe := expIdentity_16 ((ht Y).trans (by rw [algebraMapTrace]))
  have impLieMem := expEqOne_2 (ad D.L ℝ Y)
  have subDep_3 := rangeEqExp (L := D.L) Y
  rw [exp_transpose] at subgroupInProof_2
  generalize exp (φ Y) = g, exp (-φ Y) = g', exp (ad D.L ℝ Y) = G, exp (-ad D.L ℝ Y) = G' at g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog liftExistsNatGe impLieMem subDep_3
  have finrankPosTransLe := mul_eq_one_comm.1 decayLog
  replace g1 : ∀ x, φ (G *ᵥ x) = g * φ x * g' := fun x => by
    linear_combination (norm := noncomm_ring) g * g1 x * g' - decayLog * φ (G *ᵥ x) * g * g' - φ (G *ᵥ x) * decayLog
  have ge : matrixInProof_6 e * g' = g' * matrixInProof_6 e := by linear_combination (norm := noncomm_ring) g' * matrixInProof_6 e * decayLog - finrankPosTransLe * matrixInProof_6 e * g' - g' * g2 * g'
  have j : padicAlgCl_2 ϱ z (G *ᵥ J) = g * padicAlgCl_2 ϱ z J * g' := by
    rw [padicAlgCl_2, padicAlgCl_2, hφ, hφ, g1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← continuousLinearMapInProof, mul_assoc z, decayLog, mul_one]
  have sq : ∀ Z, (g * Z * g') ^ 2 * matrixInProof_6 e = g * (Z ^ 2 * matrixInProof_6 e) * g' := fun Z => by
    linear_combination (norm := noncomm_ring) g * Z * finrankPosTransLe * Z * g' * matrixInProof_6 e - g * Z * Z * ge
  refine ⟨⟨?_, fun v u v0 => ?_⟩, fun v ⟨x, hx⟩ u => ?_⟩
  · rw [j, sq, show padicAlgCl_2 ϱ z J ^ 2 * matrixInProof_6 e = -matrixInProof_6 e from injectiveMatrix_5 (by
      rw [map_mul, map_neg, pow_two, map_mul, matrixIdentity_55]
      refine k.f.ext ((k.qjImpl.mul k.qjImpl).mul q) q.existsCharZeroIsAlgClosed fun σ => ?_
      simp only [ringHomEqSupport, inlGtInr, ← diagonal_smul, diagonal_mul_diagonal, diagonal_neg]
      congr; funext l
      split_ifs with d
      · rcases mapDomainEqDegree σ l d with b | b <;> simp [b] <;> linear_combination I_mul_I
      · simp), mul_neg, neg_mul, ← g2, mul_assoc, decayLog, mul_one]
  · rw [j, ← mul_assoc, ← mul_assoc, subgroupInProof_2, mul_assoc, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mul_assoc,
      ← mulVec_mulVec]
    have b := subalgebraIdentity_6 (K := K) (Y := fun σ => diagonal fun p => σ (δ * h p)) k.qjImpl .ackMembership
    simp only [transpose_one, one_mul, ringHomEqSupport, ← diagonal_smul, diagonal_mul_diagonal, ← k.psImpl, ← matrixIdentity_55, ← map_mul matrixInProof_12] at b
    refine k.f.valuePos_98 b (fun d => v0 (by rw [← one_mulVec v, ← decayLog, ← mulVec_mulVec, d, mulVec_zero])) fun σ l d => ?_
    rw [← u, mulVec_mulVec, ← ge, ← mulVec_mulVec, show ofReal ∘ (matrixInProof_6 e *ᵥ g' *ᵥ v) = _ from comapIdentityEqOfReal _ _, mulVec_mulVec,
      show (matrixInProof_6 e).map ofReal = _ from matrixIdentity_55 e, q, ← mulVec_mulVec, inlGtInr, mulVec_diagonal] at d
    have := k.sg σ l
    generalize σ (δ * h l) = x at this ⊢
    rcases mapDomainEqDegree σ l (by_contra fun o => d (by simp [o])) with b | b
    · rw [b, Even.neg_one_zpow ⟨_, rfl⟩] at this
      simpa [b] using this
    · rw [b, Odd.neg_one_zpow ⟨n σ, by ring⟩] at this
      simpa [b, mul_add, show (1 - 2 : ℝ) = -1 by norm_num] using this
  obtain ⟨v, rfl, v1, v2⟩ : ∃ v₀, G *ᵥ v₀ = v ∧ aevalIff_2 t v₀ = v₀ ∧ ad D.L ℝ J *ᵥ ad D.L ℝ J *ᵥ v₀ = -v₀ := by
    have i := mul_eq_one_comm.1 impLieMem
    have b : G *ᵥ ad D.L ℝ J *ᵥ G' *ᵥ x = v := by rw [subDep_3.colIdentity, mulVec_mulVec x G, impLieMem, one_mulVec]; exact hx
    refine ⟨_, b, ?_, by rw [mulVec_mulVec (G' *ᵥ x), mulVec_mulVec (G' *ᵥ x), ← pow_three, hJImpl.1, neg_mulVec]⟩
    generalize ad D.L ℝ J *ᵥ G' *ᵥ x = v₀ at b
    have := congrArg (G' *ᵥ ·) (show matrixInProof_6 t *ᵥ v = v from u)
    rwa [← b, mulVec_mulVec v₀ (matrixInProof_6 t), liftExistsNatGe, ← mulVec_mulVec, mulVec_mulVec _ G', mulVec_mulVec _ G', i, one_mulVec,
      one_mulVec] at this
  rw [hφ, g1, sq, trace_mul_cycle, finrankPosTransLe, one_mul, show (g * φ v * g') ^ 2 = g * φ v ^ 2 * g' by
    linear_combination (norm := noncomm_ring) g * φ v * finrankPosTransLe * φ v * g', trace_mul_cycle, finrankPosTransLe, one_mul]
  refine ofReal_injective ?_
  rw [ofReal_mul, ofReal_mul, ← matrixEqTrace_9, ← matrixEqTrace_9, pow_two, map_mul, map_mul, p, matrixIdentity_55, k.f.trace (((k.matrixInProof_4 _).mul (k.matrixInProof_4 _)).mul q),
    k.f.trace ((k.matrixInProof_4 _).mul (k.matrixInProof_4 _)), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  generalize K.s l = σ
  have := congrArg σ (tr _ (lv.subMembership σ _ (R.ran (σ.symm ∘ comapIdentity v)) (fun p q d => ?_) (mulIdentity_978 A (by rw [← comapIdentityEqMatrix, v1]) _).symm))
  · simpa only [map_mul, map_natCast, ← traceIdentity_21, diagonalIdentityApplyIteEq] using! this
  have b := congrArg (fun x => ρ (σ.symm ∘ comapIdentity x) p q) v2
  rw [show σ.symm ∘ comapIdentity (-v) = -(σ.symm ∘ comapIdentity v) from funext fun _ => by simp [comapIdentity]] at b
  simp only [comapIdentityEqOfReal, ← comapIdentityEqOfRealHom, mulVecDotProductEq_6, R.torsionPoints, ringHomEqSupport, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul, map_neg,
    Matrix.neg_apply] at b
  have i : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ d (by
    push_cast; linear_combination ρ (σ.symm ∘ comapIdentity v) p q * (ν σ q - ν σ p) ^ 2 * i - b))
end PureShimura.MinusculeWeights.S
