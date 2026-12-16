import P.PureShimuraVarieties.GaloisActionOnPoints.HasDerivAtOfReal

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory
open Matrix Complex Filter Topology NormedSpace
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition SubfieldCountableCondition EqvSymCondition)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 subalgebraIffAnalyticAt mulAssocMulNonsingInvCancelLeft mulEqLie)
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum chartImpl E castGtIdentity)
open PureShimura.MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory (AnalyticAtAnalyticAtFunSumCondition)
variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {ξ η Z Z' : MatrixMvPolynomialCondition D.n ℂ} {G : FlipCondition D.n ℂ}

def mulMemToSubmodule (A B : FlipCondition D.n ℂ) : N.submoduleInProof_4 D.n →L[ℂ] N.submoduleInProof_4 D.n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => of.symm (A * of M * B)
      map_add' := fun M N => (congrArg (· * B) (mul_add A (of M) (of N))).trans (add_mul _ _ _)
      map_smul' := fun c M => (congrArg (· * B) (Matrix.mul_smul A c (of M))).trans (Matrix.smul_mul _ _ _) }
theorem mulIdentity_932 (A B M : FlipCondition D.n ℂ) : mulMemToSubmodule A B M = (A * M * B : FlipCondition D.n ℂ) := rfl
section
open scoped Matrix.Norms.Operator
theorem hasDerivAtInProof_5 (A : FlipCondition D.n ℂ) : HasDerivAt (F := N.submoduleInProof_4 D.n) (fun t : ℂ => (exp (t • A) : FlipCondition D.n ℂ)) A 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have := (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const A (0 : ℂ))
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
    exact this
end
open scoped Matrix.Norms.Elementwise
theorem aevalEqAlgebraMap (Z : MatrixMvPolynomialCondition D.n ℂ) : ∃ γ : ℂ → FlipCondition D.n ℂ, γ 0 = 1 ∧ (∀ t, IsUnitCondition D (γ t)) ∧
    HasDerivAt (F := N.submoduleInProof_4 D.n) γ (ad D.L ℂ Z) 0 :=
  ⟨fun t => exp (t • ad D.L ℂ Z), by simp only [zero_smul, NormedSpace.exp_zero], fun t => by
    simp only [← L.matrixMapSmulEq]
    exact ⟨isUnit_det_of_right_inverse (L.expEqOne_2 _), L.rangeEqExp _⟩, hasDerivAtInProof_5 _⟩
theorem coeffEqZero : D.co x x = 0 := by
  rw [Dt.co, show D.pm x *ᵥ comapIdentity x = 0 from N.AddEqOfEqSubTransposePowTheory.idealSpanEqZero (N.AddEqOfEqSubTransposePowTheory.valueEqZero_5 _), mulVec_zero, smul_zero]
theorem oneIdentity_12 : D.e2 0 = 1 := by rw [Dt.e2, L.valueEqZero]; simp
theorem castGtIdentity_10 (G : FlipCondition D.n ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) : D.castGt G x = D.castGt (G * E D x) D.y₀ := by
  rw [Dt.castGt, Dt.castGt, coeffEqZero, oneIdentity_12, mul_one, mul_assoc _ G]
theorem analyticAtGtCastGt_3 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {A : F → FlipCondition D.n ℂ} {p : F} (h : submonoidInProof_3 (subalgebraInProof_14 p) A)
    (x : MatrixMvPolynomialCondition D.n ℝ) : AnalyticAt ℂ (fun q => D.castGt (A q) x) p :=
  AnalyticAtAnalyticAtFunSumCondition.det (𝕜 := ℂ) (((((submonoidInProof_3.const _).mul h).mul (submonoidInProof_3.const _)).mul (submonoidInProof_3.const _)).add (submonoidInProof_3.const _))

variable (ch : EqvSymCondition) (auImpl : SubfieldCountableCondition)
include ch auImpl
theorem submoduleHasDerivAt {γ : ℂ → FlipCondition D.n ℂ} (h0 : γ 0 = 1) (h : HasDerivAt (F := N.submoduleInProof_4 D.n) γ (ad D.L ℂ Z) 0) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.castGt (γ t) x) (la D Z (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := hasDerivAtGtDet_2 (n := D.n)
  have := a.comp_hasDerivAt_of_eq 0 (((mulMemToSubmodule (D.natDegreeNeEval_2 D.y₀) (E D x * D.natDegreeNeEval_2 D.y₀)).hasFDerivAt.comp_hasDerivAt 0 h).add_const
    (1 - D.natDegreeNeEval_2 D.y₀ : FlipCondition D.n ℂ)) (Eq.trans (by rw [h0, mul_one, ← mul_assoc, (chartImpl ch auImpl hx).2.2, AutomorphicForms.P.interIdentity mvPolynomialEqSum, add_sub_cancel])
      (congrArg (fun M : FlipCondition D.n ℂ => M + (1 - D.natDegreeNeEval_2 D.y₀)) (mulIdentity_932 _ _ (γ 0)).symm))
  exact (this.congr_deriv ((congrArg A (mulIdentity_932 _ _ _)).trans (b _))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrArg (fun M : FlipCondition D.n ℂ => det (M + (1 - D.natDegreeNeEval_2 D.y₀)))
      ((mul_assoc _ _ _).trans (mulIdentity_932 _ _ _).symm))
theorem dDvdT (hx : x ∈ D.X) (a : IsUnitCondition D G) : ComapIdentitySubmoduleCondition D G x y ↔ ComapIdentitySubmoduleCondition D (G * E D x) D.y₀ y :=
  (((auImpl D).2.2 _ mvPolynomialEqSum).2.2.2 _ _ (chartImpl ch auImpl hx).1 (chartImpl ch auImpl hx).2.1).2.1 _ _ a

variable (rangeLeStar : N.NumberFieldSubmoduleCondition)
include rangeLeStar
theorem existsSubmoduleAnalyticAt (a : IsUnitCondition D G) (t : ComapIdentitySubmoduleCondition D G D.y₀ y) : ∃ Ψ : N.submoduleInProof_4 D.n → MatrixMvPolynomialCondition D.n ℂ, AnalyticAt ℂ Ψ G ∧
    (∀ Z, fderiv ℂ Ψ G (ad D.L ℂ Z * G : FlipCondition D.n ℂ) = V D Z (D.co D.y₀ y)) ∧
    ∀ O ∈ 𝓝[D.X] y, ∀ᶠ M in 𝓝 G, IsUnitCondition D M → ∃ y' ∈ O, ComapIdentitySubmoduleCondition D M D.y₀ y' ∧ D.co D.y₀ y' = Ψ M := by
  obtain ⟨Φ, analyticAtInProof_2, b, h⟩ := rangeLeStar D _ mvPolynomialEqSum _ mvPolynomialEqSum
  obtain ⟨_, -, -, h'⟩ := rangeLeStar D _ mvPolynomialEqSum _ t.1
  have hy := t.1
  have i := subIdentity_67 ch hy
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := chartImpl ch auImpl hy
  have c3Impl := mulEqLie c1 i'
  have u := mul_nonsing_inv _ a.1
  have e : mulMemToSubmodule (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) G = (1 : FlipCondition D.n ℂ) := by
    rw [mulIdentity_932, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, i]
  have m := fun x hx G y a t => (((auImpl D).2.2 x hx).2.2.2 G y a t).2.1
  refine ⟨fun M => D.co D.y₀ y + Φ (mulMemToSubmodule (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) M),
    analyticAt_const.add (analyticAtInProof_2.comp_of_eq (ContinuousLinearMap.analyticAt _ _) e), fun Z => ?_, fun O hO => ?_⟩
  · have hf := (congrArg (HasFDerivAt Φ (fderiv ℂ Φ (1 : FlipCondition D.n ℂ))) e).mpr analyticAtInProof_2.differentiableAt.hasFDerivAt
    refine (DFunLike.congr_fun ((hf.comp _ (mulMemToSubmodule _ _).hasFDerivAt).const_add _).fderiv _).trans
      ((congrArg (fderiv ℂ Φ (1 : FlipCondition D.n ℂ)) (?_ : D.e2 _ * (_ * G) * (G⁻¹ * E D y) = ad D.L ℂ _)).trans (b _ rfl))
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, c3Impl.2, mul_assoc, i, mul_one]
  have t1 : Tendsto (fun M : FlipCondition D.n ℂ => D.e2 (-D.co D.y₀ y) * M * (G⁻¹ * E D y)) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' ((continuous_const.mul continuous_id).mul continuous_const) _ _ ((mulIdentity_932 _ _ _).symm.trans e)
  have t2 : Tendsto (fun M : FlipCondition D.n ℂ => M * G⁻¹) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' (continuous_id.mul continuous_const) _ _ u
  filter_upwards [t1.eventually (h _ univ_mem), t2.eventually (h' O hO)] with M q1Impl q2Impl elimInProof_8
  have a1 := mulAssocMulNonsingInvCancelLeft (mulAssocMulNonsingInvCancelLeft c3Impl elimInProof_8) (mulAssocMulNonsingInvCancelLeft (mulEqLie a u) c1)
  have a2 := mulAssocMulNonsingInvCancelLeft elimInProof_8 (mulEqLie a u)
  obtain ⟨z, -, y1Impl, y2⟩ := q1Impl a1
  obtain ⟨y', o, t', -⟩ := q2Impl a2
  refine ⟨y', o, nonsing_inv_mul_cancel_right _ M a.1 ▸ (m _ mvPolynomialEqSum _ _ a t _ _ a2).1 t',
    (mulIdentity_133 ch ((dDvdT ch auImpl y1Impl.1 c1).1 ((m _ mvPolynomialEqSum _ _ a1 y1Impl _ _ c1).2 ?_)) ?_ ?_).trans
      (congrArg (_ + ·) (y2.trans (congrArg Φ (mulIdentity_932 _ _ _).symm)))⟩
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, i', one_mul]
    exact (dDvdT ch auImpl hy a2).1 t'
  · rw [← mulVec_mulVec, comapIdentityIdentity_40 (isRelPrimeBind ch y1Impl.1), mulVec_add, mulVec_smul, comapIdentityIdentity_40 (isRelPrimeBind ch hy), mulVecMulVecExpIdentityEq (isRelPrimeBind ch hy) (isRelPrimeBind ch y1Impl.1),
      smul_add, add_assoc]
  · rw [mulVec_add, isRelPrimeBind ch hy, isRelPrimeBind ch y1Impl.1]
theorem aevalIff_8 {γ : ℂ → FlipCondition D.n ℂ} (g0Impl : γ 0 = 1) (ga : ∀ s, IsUnitCondition D (γ s)) (valuationLtOne : HasDerivAt (F := N.submoduleInProof_4 D.n) γ (ad D.L ℂ Z) 0)
    (hx : x ∈ D.X) : ∃ c : ℂ → MatrixMvPolynomialCondition D.n ℂ, D.co D.y₀ x = c 0 ∧ HasDerivAt c (V D Z (D.co D.y₀ x)) 0 ∧
      ∀ O ∈ 𝓝[D.X] x, ∀ᶠ s in 𝓝 0, ∃ x' ∈ O, ComapIdentitySubmoduleCondition D (γ s) x x' ∧ D.co D.y₀ x' = c s := by
  obtain ⟨c1, c2, -⟩ := chartImpl ch auImpl hx
  obtain ⟨Φ, p1, p2, p3Impl⟩ := existsSubmoduleAnalyticAt ch auImpl rangeLeStar c1 c2
  have d1 := (mulMemToSubmodule 1 (E D x)).hasFDerivAt.comp_hasDerivAt 0 valuationLtOne
  have e1 : E D x = 1 * γ 0 * E D x := by rw [g0Impl, one_mul, one_mul]
  have t1 : Tendsto (fun s => 1 * γ s * E D x) (𝓝 0) (𝓝 (E D x)) :=
    d1.continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 e1.symm))
  refine ⟨fun s => Φ (1 * γ s * E D x : FlipCondition D.n ℂ), ?_, (p1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 e1).congr_deriv
    ((congrArg (fderiv ℂ Φ (E D x)) (congrArg (· * E D x) (one_mul (ad D.L ℂ Z)))).trans (p2 Z)),
    fun O hO => (t1.eventually (p3Impl O hO)).mono fun s r => ?_⟩
  · obtain ⟨y', -, r1, r2⟩ := (p3Impl _ univ_mem).self_of_nhds c1
    exact ((((auImpl D).2.2 _ mvPolynomialEqSum).2.2.2 _ _ c1 c2).1 _ r1 ▸ r2).trans (congrArg Φ e1)
  · obtain ⟨x', o, r1, r2⟩ := r (mulAssocMulNonsingInvCancelLeft (mulAssocMulNonsingInvCancelLeft N.AddEqOfEqSubTransposePowTheory.mulOneOneMulVec (ga s)) c1)
    rw [one_mul] at r1
    exact ⟨x', o, (dDvdT ch auImpl hx (ga s)).2 r1, r2⟩
theorem arithmeticActionImpl (hx : x ∈ D.X) (a : IsUnitCondition D G) (t : ComapIdentitySubmoduleCondition D G x y) : ∃ ψ : MatrixMvPolynomialCondition D.n ℂ → MatrixMvPolynomialCondition D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
    (∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, ComapIdentitySubmoduleCondition D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x')) ∧ ∀ Z,
      fderiv ℂ ψ (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) = V D (G *ᵥ Z) (D.co D.y₀ y) ∧
      fderiv ℂ (fun ξ => D.castGt (G * D.e2 ξ) D.y₀) (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) =
        (la D (G *ᵥ Z) (D.co D.y₀ y) - la D Z (D.co D.y₀ x)) * D.castGt G x := by
  obtain ⟨Ψ, q1Impl, -, q3Impl⟩ := existsSubmoduleAnalyticAt ch auImpl rangeLeStar (mulAssocMulNonsingInvCancelLeft a (chartImpl ch auImpl hx).1) ((dDvdT ch auImpl hx a).1 t)
  have valuationLtOne_3 : submonoidInProof_3 (subalgebraInProof_14 (D.co D.y₀ x)) fun ξ => G * D.e2 ξ := (submonoidInProof_3.const _).mul (ElimSubmonoidCondition.e2 (subalgebraIffAnalyticAt.2 analyticAt_id))
  obtain ⟨ψ, analyticAtGtPolynomial, mv⟩ : ∃ ψ : MatrixMvPolynomialCondition D.n ℂ → MatrixMvPolynomialCondition D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
      ∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, ComapIdentitySubmoduleCondition D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x') := by
    refine ⟨_, q1Impl.comp_of_eq valuationLtOne_3.analyticAtGtPolynomial rfl, fun O hO => ?_⟩
    filter_upwards [(valuationLtOne_3.analyticAtGtPolynomial.continuousAt.tendsto.comp (tendstoInProof_7 ch hx)).eventually (q3Impl O hO), self_mem_nhdsWithin] with x' q h
    exact (q (mulAssocMulNonsingInvCancelLeft a (chartImpl ch auImpl h).1)).imp fun y' r => ⟨r.1, (dDvdT ch auImpl h a).2 r.2.1, r.2.2⟩
  refine ⟨ψ, analyticAtGtPolynomial, mv, fun Z => ?_⟩
  obtain ⟨γ, g0Impl, ga, valuationLtOne⟩ := aevalEqAlgebraMap Z
  have u := mul_nonsing_inv _ a.1
  have mInProof_2 : G * γ 0 * G⁻¹ = 1 := by rw [g0Impl, mul_one, u]
  have placeMaxMembership := fun s => mulAssocMulNonsingInvCancelLeft (mulAssocMulNonsingInvCancelLeft a (ga s)) (mulEqLie a u)
  have relativeInequalityAtValuation : HasDerivAt (F := N.submoduleInProof_4 D.n) (fun s => (G * γ s * G⁻¹ : FlipCondition D.n ℂ)) (ad D.L ℂ (G *ᵥ Z)) 0 :=
    ((mulMemToSubmodule G G⁻¹).hasFDerivAt.comp_hasDerivAt 0 valuationLtOne).congr_deriv
      (show G * ad D.L ℂ Z * G⁻¹ = _ by rw [a.2, mul_nonsing_inv_cancel_right _ _ a.1])
  obtain ⟨c, c0, cd, ce⟩ := aevalIff_8 ch auImpl rangeLeStar g0Impl ga valuationLtOne hx
  obtain ⟨c', -, hContDiffOnEqBy, hMulIdentity_70⟩ := aevalIff_8 ch auImpl rangeLeStar (γ := fun s => G * γ s * G⁻¹) mInProof_2 placeMaxMembership relativeInequalityAtValuation t.1
  have m := ((auImpl D).2.2 _ hx).2.2.2
  have ev : ∀ᶠ s in 𝓝 0, ψ (c s) = c' s ∧
      D.castGt (G * D.e2 (c s)) D.y₀ * D.castGt (γ s) x = D.castGt (G * γ s * G⁻¹) y * D.castGt G x := by
    filter_upwards [ce _ (mv _ univ_mem), hMulIdentity_70 _ univ_mem] with s ⟨x', ⟨y', _, s1, s2⟩, s3Impl, s4Impl⟩ ⟨y'', _, cardGt, synthInstanceCheckSynthOrder⟩
    have valuationSubringMembership := ((m _ _ a t).2.1 _ _ (placeMaxMembership s)).1 cardGt
    rw [nonsing_inv_mul_cancel_right _ _ a.1] at valuationSubringMembership
    rw [← s4Impl, ← s2, ← synthInstanceCheckSynthOrder, ← castGtIdentity_10, ← castGtIdentity ch auImpl hx (ga s) s3Impl, ← castGtIdentity ch auImpl hx a t, nonsing_inv_mul_cancel_right _ _ a.1,
      (m _ _ (mulAssocMulNonsingInvCancelLeft a (ga s)) valuationSubringMembership).1 y' (((m _ _ (ga s) s3Impl).2.1 _ _ a).1 s1)]
    exact ⟨rfl, rfl⟩
  refine ⟨(analyticAtGtPolynomial.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).unique
    (hContDiffOnEqBy.congr_of_eventuallyEq (ev.mono fun _ h => h.1)), ?_⟩
  have := ((((analyticAtGtCastGt_3 valuationLtOne_3 D.y₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).fun_mul
    (submoduleHasDerivAt ch auImpl g0Impl valuationLtOne hx)).unique (((submoduleHasDerivAt ch auImpl (γ := fun s => G * γ s * G⁻¹) mInProof_2 relativeInequalityAtValuation t.1).mul_const
      (D.castGt G x)).congr_of_eventuallyEq (ev.mono fun _ h => h.2)))
  simp only [Function.comp_apply, ← c0, ← castGtIdentity_10] at this
  rw [g0Impl, castGtEqOne ch auImpl hx] at this
  linear_combination this

end PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory
