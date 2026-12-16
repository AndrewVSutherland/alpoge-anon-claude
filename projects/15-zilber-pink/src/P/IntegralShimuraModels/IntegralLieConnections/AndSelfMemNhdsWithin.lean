import P.IntegralShimuraModels.IntegralLieConnections.RowFoldr
import P.PureShimuraVarieties.GaloisActionOnPoints.VanishingIdealEqIdeal
import P.PureShimuraVarieties.GaloisActionOnPoints.HasDerivAtPiOfReal

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.P
open Matrix Finset Complex Filter Topology PureShimura.L
open GaloisActionOnPoints (HasDerivAtCondition AnalyticAtCondition_2)
open GaloisActionOnPoints.Ab (analyticAtIff iffMinpolyRootSet)
open MonodromyFramework.AlgImpl (ofRealIdentity_9 addIdentity_116 yMemPts_2)
open scoped ComplexOrder
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {x : MatrixMvPolynomialCondition D.n ℂ}

theorem starIdentity_18 (Z a : MatrixMvPolynomialCondition D.n ℂ) : star (ad D.L ℂ Z *ᵥ a) = ad D.L ℂ (star Z) *ᵥ star a :=
  (mapMatrixIdentity (starRingEnd ℂ) _ a).trans (congrArg (· *ᵥ _) (algebraMapIdentity_2 _ Z))
theorem starIdentity_38 (y : MatrixMvPolynomialCondition D.n ℝ) (a : MatrixMvPolynomialCondition D.n ℂ) : star (D.ofRealIdentity_2 y *ᵥ a) = D.ofRealIdentity_2 y *ᵥ star a := by rw [Dt.ofRealIdentity_2, starIdentity_18, AutomorphicForms.P.starEqComapIdentity]
theorem starIdentity_32 (y : MatrixMvPolynomialCondition D.n ℝ) (a : MatrixMvPolynomialCondition D.n ℂ) : star (D.natDegreeNeEval_2 y *ᵥ a) = D.pm y *ᵥ star a := by
  simp only [addIdentity_116, ofRealIdentity_9, star_neg, star_smul, star_add, starIdentity_38, star_inv₀, star_ofNat, RCLike.star_def, conj_I, map_inv₀, map_ofNat]
  module
theorem starIdentity_26 (Z a : MatrixMvPolynomialCondition D.n ℂ) : star (D.e2 Z *ᵥ a) = D.e2 (star Z) *ᵥ star a := by
  simp only [Dt.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, star_add, star_smul, starIdentity_18, star_inv₀, star_ofNat]
theorem starInProof_5 (h : CutOutInWeightContainsSpecial D x) : CutOutInWeightContainsSpecial D (star x) := fun y hy => by rw [← starIdentity_38, h y hy, star_zero]
theorem xEqZero_40 (h : CutOutInWeightContainsSpecial D x) (e : star x ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ x = 0) : x = 0 := by_contra fun z => by
  have := (ofRealPosDef D.mem.2).dotProduct_mulVec_pos z
  have q : ofRealHom.mapMatrix (D.summableGtExp D.y₀) = -(isKillingDistinct D.L ℂ * (1 + (D.ofRealIdentity_2 D.y₀ ^ 2 + D.ofRealIdentity_2 D.y₀ ^ 2))) := by
    rw [Dt.summableGtExp, two_smul, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, ofRealIdentity_10]
    simp only [map_neg, map_mul, map_add, map_one, map_pow]; rfl
  replace this := this.trans_eq (congrArg (star x ⬝ᵥ · *ᵥ x) q)
  simp [neg_mulVec, ← mulVec_mulVec, add_mulVec, sq, h _ AutomorphicForms.P.mvPolynomialEqSum, e] at this

theorem aevalEqSpan : SubmonoidCondition := fun D x h => by
  obtain ⟨e, subIdentity_4⟩ := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ex D
  have k : ∀ x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) → CutOutInWeightContainsSpecial D x := fun x h y hy => by
    have := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.colLeSpan subIdentity_4 AutomorphicForms.P.mvPolynomialEqSum (neg_ne_zero.2 I_ne_zero) GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.comapIdentityMembership_2 (fun w m => m.self_of_nhdsWithin AutomorphicForms.P.mvPolynomialEqSum) x
      (eventually_mem_nhdsWithin.mono fun z m => by
        have := h z m
        rw [ofRealIdentity_9, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
        exact (congrArg (· + _) (neg_smul I _)).trans (neg_add_eq_zero.2 this))
    rw [Dt.ofRealIdentity_2, ← GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ofRealEqComapIdentity_2 subIdentity_4 hy, ← ((GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.epsilonMulVecMulVec D e subIdentity_4).2.1 _).2, ← mulVec_mulVec, this, mulVec_zero]
  exact h.elim (k x) fun h => star_star x ▸ starInProof_5 (k _ fun y hy => by rw [← starIdentity_32, h y hy, star_zero])

theorem padicIntDistinct (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (h : y ∈ D.X) {f : GaloisActionOnPoints.DerivationMatrixCondition D} (a : AnalyticAtCondition_2 D f y) : ContinuousWithinAt f D.X y :=
  (((analyticAtIff c h).1 a).continuousAt.comp_continuousWithinAt (c.analyticAtGtPolynomial.2 y h)).congr
    (fun x e => congrArg f (c.bij.2 x e).2.1.symm) (congrArg f (c.bij.2 y h).2.1.symm)
theorem charpolyIdentity (lieClosure : F.LieClosureCondition) {f : GaloisActionOnPoints.DerivationMatrixCondition D} (h : ∀ᶠ x in 𝓝[D.X] y, ContinuousWithinAt f D.X x ∧ (D.FiniteDimensionalStarCondition x → f x = 0)) :
    ∀ᶠ x in 𝓝[D.X] y, f x = 0 := ((eventually_eventually_nhdsWithin.2 h).and self_mem_nhdsWithin).mono fun x ⟨e, m⟩ => by
  have := mem_closure_iff_nhdsWithin_neBot.1 ((lieClosure D).2.2 ⊤ x ⟨m, fun _ _ _ _ => trivial, yMemSubmodule⟩)
  have s : {x' ∈ D.submoduleSubmodule ⊤ x | D.FiniteDimensionalStarCondition x'} ⊆ D.X := fun _ p => p.1.1
  exact tendsto_nhds_unique_of_eventuallyEq ((e.self_of_nhdsWithin m).1.mono s) tendsto_const_nhds
    (((e.filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin).mono fun z p => p.1.2 p.2.2)

theorem andSelfMemNhdsWithin (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (lieClosure : F.LieClosureCondition) (evalIdentity_4 : MvPolynomialTotalDegreeCondition_3) : AlgebraMapFintCondition := fun D K μ r k y hy o h => by
  have e1 : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ ∀ k, r k ∈ μ.O x :=
    .and self_mem_nhdsWithin (eventually_all.2 fun k => ((μ.hom y hy).2.2.2 _ (o k)).2.2.1)
  have cp : Continuous D.pm := (((AutomorphicForms.P.continuousInProof_18.comp AutomorphicForms.P.continuousComapIdentity).const_smul I).sub ((AutomorphicForms.P.continuousInProof_18.comp AutomorphicForms.P.continuousComapIdentity).pow 2)).const_smul (2 : ℂ)⁻¹
  have e2 := eventually_all.2 fun j => charpolyIdentity lieClosure (f := fun x => ((μ.val x ∘ r) ᵥ* D.pm x) j) ((e1.and h).mono fun x p =>
    ⟨tendsto_finset_sum univ fun k _ => (padicIntDistinct K.toMatrixIsOpenConvexIsConnectedData p.1.1 ((μ.hom x p.1.1).2.2.2 _ (p.1.2 k)).2.2.2.1).mul
      (cp.matrix_elem k j).continuousWithinAt, fun m => congrFun (p.2 m) j⟩)
  refine funext fun j => ((μ.hom y hy).2.2.2 _ (o j)).2.2.2.2.1 ((e1.and (eventually_eventually_nhdsWithin.2 e2)).mono
    fun x ⟨⟨m, o⟩, e⟩ => congrFun (?_ : μ.val x ∘ r = 0) j)
  have q : ∀ z, ∀ x' ∈ D.X, D.e2 (K.B.map star *ᵥ star (K.cd x')) *ᵥ star z = star (AutomorphicForms.P.E D x' *ᵥ z) := fun z x' p => by
    rw [starIdentity_26, ← (K.bij.2 x' p).2.2]
    exact congrArg (D.e2 · *ᵥ _) (mapMatrixIdentity (starRingEnd ℂ) _ _).symm
  have z := fun z => evalIdentity_4 _ _ (fun v => μ.val (K.pt v) ∘ r) (fun u => D.e2 (K.B.map star *ᵥ u) *ᵥ star (D.natDegreeNeEval_2 D.y₀ *ᵥ z)) (K.cd x)
    (AnalyticAt.pi fun k => (analyticAtIff K.toMatrixIsOpenConvexIsConnectedData m).1 ((μ.hom x m).2.2.2 _ (o k)).2.2.2.1)
    (fun u => have a : MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.AnalyticAtAnalyticAtFunSumCondition ℂ (fun u => ad D.L ℂ (K.B.map star *ᵥ u)) u := .ad D.L (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval (K.B.map star).mulVecLin u)
      ((((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.AnalyticAtAnalyticAtFunSumCondition.const 1).add a).add (a.sNeMass.smul (2 : ℂ)⁻¹)).valuationStrictBound analyticAt_const).differentiableAt)
    ((((iffMinpolyRootSet K.toMatrixIsOpenConvexIsConnectedData m).1 e).and (K.op.1.eventually_mem (K.bij.2 x m).1)).mono fun v p => by
      have := q (D.natDegreeNeEval_2 D.y₀ *ᵥ z) _ (K.bij.1 v p.2).1
      rw [(K.bij.1 v p.2).2] at this
      beta_reduce
      rw [this, mulVec_mulVec, ← (AutomorphicForms.P.chartMulIdentity ch auImpl (K.bij.1 v p.2).1).a, ← mulVec_mulVec, starIdentity_32, dotProduct_mulVec,
        funext p.1]
      exact zero_dotProduct _)
  simp only [(K.bij.2 x m).2.1] at z
  have k' : ∀ W, CutOutInWeightContainsSpecial D W → (μ.val x ∘ r) ⬝ᵥ W = 0 := fun W p => (subringInProof_10.mprInProof m (fun i => subringInProof_10.mul m ⟨o i, rfl⟩ (subringInProof_10.const m (W i)))
    univ).2.symm.trans ((congrArg _ (k W p)).trans (subringInProof_10.aevalIff m).2)
  obtain ⟨W, hW⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (AutomorphicForms.P.isUnitDet_3 (D := D))) (μ.val x ∘ r)
  simp only [← hW, ← dotProduct_mulVec] at z k' ⊢
  have w : CutOutInWeightContainsSpecial D W := aevalEqSpan D W (.inr fun x' p => eq_zero_of_vecMul_eq_zero (detNeZero D.mem) (dotProduct_eq_zero _ fun u => by
    have i := AutomorphicForms.P.chartMulIdentity ch auImpl p
    have := z ((AutomorphicForms.P.E D x')⁻¹ *ᵥ D.natDegreeNeEval_2 x' *ᵥ star u) (star (K.cd x'))
    rw [q _ _ p, mulVec_mulVec (star u), mulVec_mulVec, mulVec_mulVec, mul_assoc, i.b, mul_nonsing_inv_cancel_left _ _ i.u,
      starIdentity_32, star_star, ← toBilin'_apply'] at this
    rw [← dotProduct_mulVec, ← toBilin'_apply']
    exact (MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mapSmulMapSubEq x' W u).symm.trans this))
  rw [xEqZero_40 w ((traceIdentityTraceMulCommEq _ _).trans (k' _ (starInProof_5 w))), zero_vecMul]

end PureShimura.IntegralLieConnections.P
