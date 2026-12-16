import P.PureShimuraBounds.AlgebraicPointConditions.InvHasDerivAtPi

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NeIffEvalMvPolynomialTheory.hDataConditionGtPolynomialIdentity
open MvPolynomial Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
theorem mvPolynomialAlgebIdentity : MvPolynomialIsOpenCondition := fun N κ μ _ _ Ω θ k a₀ op analyticAtGtPolynomial li mvPolynomialInProof h lieLeNorm => ⟨algebIdentity mvPolynomialInProof h lieLeNorm, fun a g v m q₀ r => by
  have cn := (matrixIdentity_481 g.hom mvPolynomialInProof Ω θ).symm.trans g.im
  obtain ⟨v₀, m₀, r₀⟩ := cn.le ⟨v, m, r⟩
  obtain ⟨Ψ, b1Impl, b2Impl, b3Impl⟩ : ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧ (∀ᶠ q in 𝓝 q₀, (q ∈ addSubgroupLam Ω fun v => matrixInProof_44 a₀ (θ v)) →
      IdealIndRenameBindData (matrixInProof_44 a₀ (θ (Ψ q))) q) ∧ ∀ᶠ z in 𝓝 (v₀, q₀), IdealIndRenameBindData (matrixInProof_44 a₀ (θ z.1)) z.2 → Ψ z.2 = z.1 := by
    obtain ⟨t, -, P, -, b, c⟩ := inv' lieLeNorm m₀
    obtain ⟨Ψ, a1, a2, a3⟩ := li v₀ m₀ _ ((c v₀ m₀ q₀ r₀).2 (b _ r₀))
    have t1 := (analyticAtInProof_23 P q₀).continuousAt.tendsto
    have ne := (AnalyticOnNhd.eval_mvPolynomial (P t) q₀ trivial).continuousAt.eventually_ne (b _ r₀)
    have t2 : Tendsto Prod.fst (𝓝 (v₀, q₀)) (𝓝 v₀) := continuousAt_fst
    have t3Impl : Tendsto Prod.snd (𝓝 (v₀, q₀)) (𝓝 q₀) := continuousAt_snd
    refine ⟨Ψ ∘ matrixInProof_44 P, a1.comp (analyticAtInProof_23 P q₀), ?_, ?_⟩
    · filter_upwards [t1.eventually a2, ne] with q h1 h2 ⟨y, y1Impl, r⟩
      have := (c y y1Impl q r).2 h2
      exact mvPolynomialEqAeval (divNeZeroMapNeZero h (mvPolynomialEqAeval (h1 ⟨y, y1Impl, this⟩) (psImpl this))) r
    · filter_upwards [(t2.prodMk_nhds (t1.comp t3Impl)).eventually a3, t3Impl.eventually ne, t2.eventually (op.mem_nhds m₀)] with z h1 h2 h3 r
      exact h1 ((c _ h3 _ r).2 h2)
  obtain ⟨s, s0, rfl⟩ := r
  have f1 : AnalyticAt ℂ (fun u => s • matrixInProof_44 a (θ u)) v := ((analyticAtInProof_23 a _).comp (analyticAtGtPolynomial v m)).fun_const_smul
  have e0 : Ψ (s • matrixInProof_44 a (θ v)) = v₀ := b3Impl.self_of_nhds r₀
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = fun u => Ψ (s • matrixInProof_44 a (θ u)) := ⟨_, rfl⟩
  have f2 : AnalyticAt ℂ Φ v := hΦ ▸ b1Impl.comp_of_eq' f1 rfl
  have e1 : Φ v = v₀ := hΦ ▸ e0
  have k1Impl : ∀ᶠ u in 𝓝 v, IdealIndRenameBindData (matrixInProof_44 a₀ (θ (Φ u))) (matrixInProof_44 a (θ u)) := by
    filter_upwards [f1.continuousAt.tendsto.eventually b2Impl, op.mem_nhds m] with u h1 h2
    exact hΦ ▸ mvPolynomialEqAeval (h1 (cn.le ⟨u, h2, s, s0, rfl⟩)) (psImpl ⟨s, s0, rfl⟩)
  obtain ⟨J, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := ift f2 fun w finsuppStrictBound => by
    obtain ⟨l, rfl, d⟩ := aevalNeIdeal v w
    have tendstoGtCoeff := d.continuousAt.tendsto
    have d1 := (analyticAtGtPolynomial _ m).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
    generalize fderiv ℂ θ (l 0) w = w' at d1
    have d2 := ((analyticAtInProof_23 a₀ _).comp (analyticAtGtPolynomial _ m₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (f2.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d) e1.symm
    rw [finsuppStrictBound, map_zero] at d2
    obtain ⟨c, c0, e2⟩ := k1Impl.self_of_nhds
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (lieLeNorm _ m₀).1
    have e3Impl := fun i => finrankStrictBound (((polynomialNeEval d1 (a i)).fun_mul (hasDerivAt_pi.1 d2 j)).fun_sub ((polynomialNeEval d1 (a j)).fun_mul (hasDerivAt_pi.1 d2 i)))
      ((tendstoGtCoeff.eventually k1Impl).mono fun t ⟨s, _, e⟩ => by
        show matrixInProof_44 a (θ (l t)) i * matrixInProof_44 a₀ (θ (Φ (l t))) j - matrixInProof_44 a (θ (l t)) j * matrixInProof_44 a₀ (θ (Φ (l t))) i = 0
        rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
    simp only [Function.comp_apply, Pi.zero_apply, mul_zero, add_zero, e1, sub_eq_zero] at e3Impl e2 hj
    obtain ⟨b, hb⟩ : ∃ b : ℂ, b * k * (c * matrixInProof_44 a₀ (θ v₀) j) = ∑ i, eval (θ (l 0)) (pderiv i (a j)) * w' i :=
      ⟨_, by rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.2 mvPolynomialInProof.ne') (mul_ne_zero c0 hj))]⟩
    obtain ⟨γ, g0Impl, g1, g2⟩ : ∃ γ : ℂ → κ → ℂ, γ 0 = θ (l 0) ∧ HasDerivAt γ (w' - b • θ (l 0)) 0 ∧ ∀ᶠ t in 𝓝 0, IdealIndRenameBindData (θ (l t)) (γ t) := by
      have d3 := ((hasDerivAt_id (0 : ℂ)).const_mul b).const_sub 1
      exact ⟨fun t => (1 - b * t) • θ (l t), by simp, (d3.fun_smul d1).congr_deriv (by simp [sub_eq_add_neg]),
        (d3.continuousAt.eventually_ne (by simp)).mono fun t n => ⟨_, n, rfl⟩⟩
    rw [g.imm _ ⟨_, m, 1, one_ne_zero, (one_smul _ _).symm⟩ (w' - b • θ (l 0)) (fun G u => (by
      have := finrankStrictBound (polynomialNeEval g1 G) ((g2.and (tendstoGtCoeff.eventually (op.mem_nhds m))).mono fun t n => u _ ⟨_, n.2, n.1⟩)
      rwa [g0Impl] at this)) fun i => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, evalEqCons (g.hom i)]
        refine sub_eq_zero.2 (mul_right_cancel₀ hj ?_)
        rw [e3Impl, ← hb, show eval (θ (l 0)) (a i) = c * matrixInProof_44 a₀ (θ v₀) i from congrFun e2 i]; ring] at g1
    obtain ⟨Θ, a1, -, a3⟩ := li _ m _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    have mulLePow := a1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 g1 g0Impl.symm
    rw [map_zero] at mulLePow
    exact d.unique (mulLePow.congr_of_eventuallyEq ((((tendstoGtCoeff.prodMk_nhds (g0Impl ▸ g1.continuousAt.tendsto)).eventually a3).and g2).mono
      fun t n => (n.1 n.2).symm))
  have e4 : J v₀ = v := e1 ▸ j2Impl.self_of_nhds
  rw [e1] at j1Impl hValuationSubringGtPowerSeries
  have t1 : Tendsto Ψ (𝓝 (s • matrixInProof_44 a (θ v))) (𝓝 v₀) := e0 ▸ b1Impl.continuousAt.tendsto
  have t2 : Tendsto J (𝓝 v₀) (𝓝 v) := e4 ▸ j1Impl.continuousAt.tendsto
  have t3Impl : Tendsto Prod.fst (𝓝 (v, s • matrixInProof_44 a (θ v))) (𝓝 v) := continuousAt_fst
  have univPiFinset : Tendsto Φ (𝓝 v) (𝓝 v₀) := e1 ▸ f2.continuousAt.tendsto
  refine ⟨J ∘ Ψ, j1Impl.comp_of_eq b1Impl e0, ?_, ?_⟩
  · filter_upwards [b2Impl, t1.eventually hValuationSubringGtPowerSeries, (t2.comp t1).eventually k1Impl] with q h1 h2 h3 u
    rw [Function.comp_apply, h2] at h3
    exact mvPolynomialEqAeval (psImpl h3) (h1 (cn.le u))
  · filter_upwards [((univPiFinset.comp t3Impl).prodMk_nhds continuousAt_snd).eventually b3Impl, t3Impl.eventually k1Impl, t3Impl.eventually j2Impl] with z h1 h2 h3 u
    exact (congrArg J (h1 (mvPolynomialEqAeval h2 u))).trans h3⟩

end PureShimuraBounds.NeIffEvalMvPolynomialTheory.hDataConditionGtPolynomialIdentity
