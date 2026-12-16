import Mathlib
import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Filter Topology

theorem analyticAtEqZ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) (a : E) (e : E ≃L[ℂ] F) (hf : AnalyticAt ℂ f a)
    (hd : fderiv ℂ f a = (e : E →L[ℂ] F)) :
    ∃ ψ : F → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  have hs : HasStrictFDerivAt f (e : E →L[ℂ] F) a := hd ▸ hf.hasStrictFDerivAt
  obtain ⟨p, hp⟩ := hf
  refine ⟨hs.localInverse f e a, ?_, hs.eventually_left_inverse, hs.eventually_right_inverse⟩
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℂ E F).symm e := by
    rw [← hd, hp.fderiv_eq]; simp
  exact ⟨_, (hs.toOpenPartialHomeomorph f).hasFPowerSeriesAt_symm
    hs.mem_toOpenPartialHomeomorph_source hp h1⟩

theorem analyticAtEqZ_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : E → E) (a : E) (hf : AnalyticAt ℂ f a) (hi : Function.Injective (fderiv ℂ f a)) :
    ∃ ψ : E → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℂ f a : E →ₗ[ℂ] E) hi).toContinuousLinearEquiv
  exact analyticAtEqZ f a e hf (by ext x; rfl)

theorem hleftInProof : AnalyticAtInjectiveCondition := by
  intro κ _ φ v hφ hi
  exact analyticAtEqZ_2 φ v hφ hi

theorem mvPolynomialGt_46 {d : Type} [Fintype d] (c : MvPolynomial d ℂ) (w : d → ℂ) :
    AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.eval w c) w := by
  induction c using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun w : d → ℂ => w i) w :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt w
    simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul hi

theorem analyticAtInProof_60 {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (q : (d → ℂ) × ℂ) :
    AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => subInProof_4 P q.1 q.2) q := by
  have h : (fun q : (d → ℂ) × ℂ => subInProof_4 P q.1 q.2) = fun q =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i := by
    funext q
    simp only [subInProof_4, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [h]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := q) (Finset.range (P.natDegree + 1))
    (f := fun i (q : (d → ℂ) × ℂ) => MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i)
    (fun i _ => ((mvPolynomialGt_46 (P.coeff i) q.1).comp analyticAt_fst).mul (analyticAt_snd.pow i))
  convert this using 1
  funext q
  simp [Finset.sum_apply]

theorem analyticAtAnalyticAt : addSubgroupToAffine := by
  intro d _ P finsuppStrictBound y0Impl h0 h1
  have hAnalyticOnNhdIdentity := analyticAtInProof_60 P
  have hAnalyticAt_5 : AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => (q.1, subInProof_4 P q.1 q.2)) (finsuppStrictBound, y0Impl) :=
    analyticAt_fst.prod (hAnalyticOnNhdIdentity _)
  have hL := (hAnalyticOnNhdIdentity (finsuppStrictBound, y0Impl)).differentiableAt.hasFDerivAt
  have hNatDegreeLeG := (hasFDerivAt_fst (𝕜 := ℂ) (p := (finsuppStrictBound, y0Impl))).prodMk hL
  have hcomp : (fderiv ℂ (fun q : (d → ℂ) × ℂ => subInProof_4 P q.1 q.2) (finsuppStrictBound, y0Impl)).comp
      (ContinuousLinearMap.inr ℂ (d → ℂ) ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (subInProof_4 (Polynomial.derivative P) finsuppStrictBound y0Impl) := by
    have A := hL.comp y0Impl (hasFDerivAt_prodMk_right finsuppStrictBound y0Impl)
    have B := ((Polynomial.map (MvPolynomial.eval finsuppStrictBound) P).hasDerivAt y0Impl).hasFDerivAt
    refine A.unique ?_
    have e1 : ((fun q : (d → ℂ) × ℂ => subInProof_4 P q.1 q.2) ∘ fun y : ℂ => (finsuppStrictBound, y)) =
        fun y => (Polynomial.map (MvPolynomial.eval finsuppStrictBound) P).eval y := by
      funext y; rfl
    have e2 : subInProof_4 (Polynomial.derivative P) finsuppStrictBound y0Impl =
        (Polynomial.map (MvPolynomial.eval finsuppStrictBound) P).derivative.eval y0Impl := by
      simp only [subInProof_4, Polynomial.derivative_map]
    rw [e1, e2]
    exact B
  have hinj : Function.Injective
      (fderiv ℂ (fun q : (d → ℂ) × ℂ => (q.1, subInProof_4 P q.1 q.2)) (finsuppStrictBound, y0Impl)) := by
    rw [hNatDegreeLeG.fderiv, injective_iff_map_eq_zero]
    intro v hvImpl
    have hv1 : v.1 = 0 := congrArg Prod.fst hvImpl
    have hv2Impl : (fderiv ℂ (fun q : (d → ℂ) × ℂ => subInProof_4 P q.1 q.2) (finsuppStrictBound, y0Impl)) v = 0 :=
      congrArg Prod.snd hvImpl
    have hv' : v = (0, v.2) := Prod.ext hv1 rfl
    have h3 := congrArg (fun L : ℂ →L[ℂ] ℂ => L v.2) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul] at h3
    rw [← hv', hv2Impl] at h3
    have h4 : v.2 = 0 := by
      rcases mul_eq_zero.1 h3.symm with h | h
      · exact h
      · exact absurd h h1
    exact Prod.ext hv1 h4
  obtain ⟨ψ, hHleftHright, hleft, hright⟩ := analyticAtEqZ_2 _ (finsuppStrictBound, y0Impl) hAnalyticAt_5 hinj
  have mvPowerSeriesConstantCoeff_4 : ((finsuppStrictBound, (0 : ℂ)) : (d → ℂ) × ℂ) =
      (fun q : (d → ℂ) × ℂ => (q.1, subInProof_4 P q.1 q.2)) (finsuppStrictBound, y0Impl) := by
    simp [h0]
  have hAnalyticAtIdentity_18 : AnalyticAt ℂ ψ (finsuppStrictBound, 0) := by rw [mvPowerSeriesConstantCoeff_4]; exact hHleftHright
  have hHleft : ∀ᶠ z in 𝓝 ((finsuppStrictBound, 0) : (d → ℂ) × ℂ), ((ψ z).1, subInProof_4 P (ψ z).1 (ψ z).2) = z := by
    rw [mvPowerSeriesConstantCoeff_4]; exact hright
  have hembImpl : AnalyticAt ℂ (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) finsuppStrictBound :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun w => (ψ (w, 0)).2, analyticAt_snd.comp (hAnalyticAtIdentity_18.comp_of_eq hembImpl rfl), ?_, ?_, ?_⟩
  · have h00Impl : ψ (finsuppStrictBound, 0) = (finsuppStrictBound, y0Impl) := by
      rw [mvPowerSeriesConstantCoeff_4]; exact hleft.self_of_nhds
    show (ψ (finsuppStrictBound, 0)).2 = y0Impl
    rw [h00Impl]
  · have ht : Tendsto (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) (𝓝 finsuppStrictBound) (𝓝 (finsuppStrictBound, 0)) :=
      hembImpl.continuousAt.tendsto
    filter_upwards [ht.eventually hHleft] with w hw
    have hw1 : (ψ (w, 0)).1 = w := congrArg Prod.fst hw
    have hw2Impl : subInProof_4 P (ψ (w, 0)).1 (ψ (w, 0)).2 = 0 := congrArg Prod.snd hw
    rw [hw1] at hw2Impl
    exact hw2Impl
  · filter_upwards [hleft] with q hq realInProof_31
    have hq' : ψ (q.1, 0) = q := by rw [← realInProof_31]; exact hq
    exact (congrArg Prod.snd hq').symm

end SiegelModularVarieties.SequenceOfBlowupsCondition
