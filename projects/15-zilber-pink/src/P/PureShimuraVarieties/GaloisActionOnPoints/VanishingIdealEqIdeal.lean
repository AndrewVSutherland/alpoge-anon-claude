import P.PureShimuraVarieties.GaloisActionOnPoints.RelativeInequalityAt
import P.PureShimuraVarieties.DerivativeEstimates.BijMulVecMulVec

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.Ab
open Matrix Complex Filter Topology Metric
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) {y : MatrixMvPolynomialCondition D.n ℝ} {f : DerivationMatrixCondition D}

theorem evalDistinct_7 (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : AnalyticAtIsLinearMapCondition := fun D => by
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨G, h⟩ := AdelicGaloisAction.Ab.finrankIdentity c hc ce AutomorphicForms.P.mvPolynomialEqSum
  rw [c.op.2.2.2.2] at h
  exact ⟨⟨c, G, h⟩⟩

theorem tendstoInProof (h : y ∈ D.X) : Tendsto c.pt (𝓝 (c.cd y)) (𝓝[D.X] y) :=
  let ⟨a, b, _⟩ := c.bij.2 y h
  tendsto_nhdsWithin_iff.2 ⟨(c.analyticAtGtPolynomial.1 _ a).continuousAt.tendsto.mono_right (congrArg 𝓝 b).le,
    (c.op.1.eventually_mem a).mono fun v hvImpl => (c.bij.1 v hvImpl).1⟩
theorem iffMinpolyRootSet (h : y ∈ D.X) {p : MatrixMvPolynomialCondition D.n ℝ → Prop} : (∀ᶠ x in 𝓝[D.X] y, p x) ↔ ∀ᶠ v in 𝓝 (c.cd y), p (c.pt v) :=
  ⟨fun a => (tendstoInProof c h).eventually a, fun a => (((c.analyticAtGtPolynomial.2 y h).tendsto.eventually a).and self_mem_nhdsWithin).mono
    fun x b => (congrArg p (c.bij.2 x b.2).2.1).mp b.1⟩
theorem analyticAtIff (h : y ∈ D.X) : AnalyticAtCondition_2 D f y ↔ AnalyticAt ℂ (fun v => f (c.pt v)) (c.cd y) := by
  obtain ⟨F, -, hF⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c
  obtain ⟨a, -, b⟩ := c.bij.2 y h
  exact ⟨fun ⟨φ, p, q⟩ => (p.comp_of_eq (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval c.B.mulVecLin _) b).congr
      ((((iffMinpolyRootSet c h).1 q).and (c.op.1.eventually_mem a)).mono fun v e => (e.1.trans (congrArg φ (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.submatrixEqMatrix c e.2))).symm),
    fun p => ⟨fun ξ => f (c.pt (F ξ)), p.comp_of_eq (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval F _) (hF y h), eventually_mem_nhdsWithin.mono
      fun x e => congrArg f ((congrArg c.pt (hF x e)).trans (c.bij.2 x e).2.1).symm⟩⟩

theorem mvPolynomialEqAdjoin {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : E → ℂ} {v : E} (a : AnalyticAt ℂ F v)
    (b : AnalyticAt ℂ G v) (h : ∀ᶠ w in 𝓝 v, F w * G w = 0) : F =ᶠ[𝓝 v] 0 ∨ G =ᶠ[𝓝 v] 0 := by
  obtain ⟨r, p, s⟩ := Metric.mem_nhds_iff.1 (a.eventually_analyticAt.and (b.eventually_analyticAt.and h))
  refine or_iff_not_imp_left.2 fun z => ?_
  obtain ⟨w, w1Impl, w2Impl⟩ := ((not_eventually.1 z).and_eventually (ball_mem_nhds v p)).exists
  exact (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun u e => (s e).2.1) (convex_ball v r).isPreconnected w2Impl
    ((((s w2Impl).1.continuousAt.eventually_ne w1Impl).and (isOpen_ball.eventually_mem w2Impl)).mono
      fun u e => (mul_eq_zero.1 (s e.2).2.2).resolve_left e.1)).eventuallyEq_of_mem (ball_mem_nhds v p)

theorem vanishingIdealEqIdeal_2 (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) : DifferentiableAnalyticOnNhdCondition := fun D f => by
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨-, -, -, -, m⟩ := minpolyIdentity D c
  refine ⟨(m f).trans ⟨fun a y h => (analyticAtIff c h).2 (a _ (c.bij.2 y h).1), fun a v h =>
      (congrArg _ (c.bij.1 v h).2).mp ((analyticAtIff c (c.bij.1 v h).1).1 (a _ (c.bij.1 v h).1))⟩, fun y h a => ?_,
    fun g S o p a y h e x hx => ?_⟩
  · have a := (analyticAtIff c h).1 a
    exact ⟨(a.continuousAt.comp_continuousWithinAt (c.analyticAtGtPolynomial.2 y h)).congr (fun x e => congrArg f (c.bij.2 x e).2.1.symm)
        (congrArg f (c.bij.2 y h).2.1.symm),
      (((c.analyticAtGtPolynomial.2 y h).tendsto.eventually a.eventually_analyticAt).and self_mem_nhdsWithin).mono
        fun x e => (analyticAtIff c e.2).2 e.1, fun g b e => (mvPolynomialEqAdjoin a ((analyticAtIff c h).1 b) ((iffMinpolyRootSet c h).1 e)).imp
          (iffMinpolyRootSet c h (p := fun x => f x = 0)).2 (iffMinpolyRootSet c h (p := fun x => g x = 0)).2⟩
  · have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := fun v => f (c.pt v)) (g := fun v => g (c.pt v))
      (by rintro _ ⟨x, b, rfl⟩; exact (analyticAtIff c (o x b).1).1 (a x b).1)
      (by rintro _ ⟨x, b, rfl⟩; exact (analyticAtIff c (o x b).1).1 (a x b).2)
      (p.image c.cd (c.analyticAtGtPolynomial.2.mono fun x b => (o x b).1)) ⟨y, h, rfl⟩ ((iffMinpolyRootSet c (o y h).1).1 e) ⟨x, hx, rfl⟩
    simpa only [(c.bij.2 x (o x hx).1).2.1] using this

end PureShimura.GaloisActionOnPoints.Ab
