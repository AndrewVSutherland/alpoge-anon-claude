import P.MixedShimuraVarieties.MixedShimuraData.BijOnConnectedComponentIn
import P.SiegelModularVarieties.BoundedRealizations.FillMetric
import P.SiegelModularVarieties.UniformizingMaps.Chart

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyFramework.P
open SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps
open OptimalSubvarieties.UniformizingMaps.P (mvPolynomialEqZero_28 analyticAtGtMvPolynomial_2 analyticAtGt_10 mvPolynomialRenameInjectiveGt mvPolynomialRenameGt pEqZero_3 valueEqZero_223)
open Matrix Complex Filter Topology Metric
variable {G : MatrixMvPolynomialMatrixZeroLocus} {m : Type} [Fintype m] (U : IooCarrierCondition G m)

theorem valuationBoundImage {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule G d e)} {Γ : Subgroup (submoduleAddSubmonoid G)}
    (hS : MvPolynomialSubgroupMemZeroLocusData h S Γ) (F : inrIdentitySubmodule G d e → ℂ) (hA : ∀ p ∈ S, AnalyticAt ℂ F p) (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, inrIdentity γ p.2) = F p)
    (hE : ∀ β, Lift h S β → ExpCondition_11 fun u => F (β u)) : PolynomialMvPolynomialCondition_2 S Prod.fst F := by
  obtain ⟨P, P0, hP⟩ := mvPolynomialEqZero_28 h (valuationBound_9 S F) (hscalarHsurjHball d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, b1Impl, b2Impl, b3Impl⟩ := analyticOnNhdIdentity_2 hS hF hw
    refine ⟨r, hr, _, b1Impl.image _, ?_, b3Impl⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((b2Impl σ hσ).2 x hx))
      (analyticAt_id.prod ((b2Impl σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, b1Impl, b2Impl, b3Impl⟩ := vIdentity_23 denSymHconnLoc hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (b2Impl β hβ)
    obtain ⟨M, hM⟩ := (b1Impl.image C).bddAbove
    refine ⟨|M|, fun u u1 primrecGtUnpair v hvImpl => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := b3Impl u (by linarith) v hvImpl
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 primrecGtUnpair).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem analyticAtGt_30 (f : matrixInProof_34 G → m) {v : submoduleInProof_9 G} (hvImpl : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.analyticAtGtPolynomial v hvImpl) (f p)

theorem submoduleEqZ_2 (f : matrixInProof_34 G → m) {v : submoduleInProof_9 G} (hvImpl : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : submoduleInProof_9 G → submoduleInProof_9 G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := denSymInlInr _ _ v (analyticAtGt_30 U f hvImpl) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact hvImpl))

theorem evalIdentity_18 (fill : SiegelModularVarieties.IdealMvPolynomialCondition_4) (f : matrixInProof_34 G → m) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1))
    (hx : ∀ j, PolynomialMvPolynomialCondition_2 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) : ∃ P, IsPrimeMvPolynomialCondition_2 U P := by
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, hvImpl, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => analyticAtGtMvPolynomial_2 (U.analyticAtGtPolynomial y hy) b) hc hvImpl ?_
    filter_upwards [(analyticAtGtMvPolynomial_2 (U.analyticAtGtPolynomial v hvImpl) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds hvImpl] with y y1Impl y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left y1Impl
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (matrixInProof_34 G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (matrixInProof_34 G)) _ pr rfl
    (fillFillHnorm m _ _ (f ∘ e) pr (mvPolynomialRenameInjectiveGt (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => mvPolynomialRenameGt (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := submoduleEqZ_2 U f hv1 hi
    refine pEqZero_3 (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, subInProof_4 P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, subInProof_4, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v hvImpl => ?_)
    rw [← ev]
    exact hP v hvImpl
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.analyticAtGtPolynomial.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, hvImpl, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v hvImpl (ball_subset_closedBall b)
    exact ⟨_, k, (U.intermediateFieldAlgebraicNumbers γ hγ v hvImpl).2⟩
  · rintro _ ⟨v, hvImpl, rfl⟩ -
    let L : (Fin (Fintype.card (matrixInProof_34 G)) → ℂ) →L[ℂ] submoduleInProof_9 G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using hvImpl)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.analyticAtGtPolynomial _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.analyticAtGtPolynomial v hvImpl).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', i1Impl⟩ := U.imm v hvImpl
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at i1Impl
    rw [d2.fderiv]
    intro a b k
    have k1Impl : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have k2Impl : L a = L b := i1Impl (by simp only [ContinuousLinearMap.comp_apply, k1Impl])
    funext i
    simpa [L] using congrFun k2Impl (e i)

theorem isAlgebraicInProof_11 {P} (f : matrixInProof_34 G → m) (hZImpl : IsPrimeMvPolynomialCondition_2 U P) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) {φ} (hφ : AnalyticOnNhd ℂ φ U.Ω)
    (hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (submoduleInProof_13 γ v) = φ v) (ht : lamInProof U φ) : PolynomialMvPolynomialCondition_2 U.Ω (fun v p => U.x v (f p)) φ := by
  choose R intermediateFieldFrame hR using coeffNeEval elimCondition_9 fderivGtInlInr hcoordEach_7 fillFillHnorm hscalarInProof_2 G m U P f hZImpl
  obtain ⟨Q, hQ⟩ := fderivGtInlInr _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [intermediateFieldFrame j, j.elim])
  have bindEqAdd : ∀ p ∈ openPartialHomeomorphEqTarget U Q, SubMatrixRelEqCases U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, powerSeries, hT⟩ := valuationBoundImage (denSymInlInr_3 G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : inrIdentitySubmodule G (matrixInProof_34 G) Empty => p.2.1) (hφ _ (bindEqAdd p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (bindEqAdd p hp).2.1) fun β hβ => ht _ (pNeNatDegree G m _ Empty U Q _ β bindEqAdd hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) powerSeries,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => subInProof_4 (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v hvImpl => analyticAtGt_10 (analyticAtGt_30 U f hvImpl) (hφ v hvImpl) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := submoduleEqZ_2 U f hv1 hi
  filter_upwards [a1, (analyticAtGt_30 U f hv1).continuousAt.eventually a2.eventually_nhds] with v b1Impl b2Impl
  simp only [subInProof_4, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    b2Impl.self_of_nhds.1.prod analyticAt_const, by simp only [b1Impl], ?_⟩
  filter_upwards [b2Impl, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact valueEqZero_223 k this
  · exact j.elim

theorem existsAddSubgroup (fill : SiegelModularVarieties.IdealMvPolynomialCondition_4) : MixedShimura.AddSubgroupMatrixCondition_2 := by
  intro G m _ U P Λ φ hZImpl hc le singleMembership analyticAtGtPolynomial inv ht
  obtain ⟨v, hvImpl⟩ : U.Ω.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => hZImpl.1.ne_top (Ideal.radical_eq_top.1 (by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hZImpl.2, e, Set.image_empty, MvPolynomial.vanishingIdeal_empty]))
  obtain ⟨f, hf⟩ := U.imm v hvImpl
  let V : IooCarrierCondition G m := ⟨Λ, U.Ω, U.x, U.isOpen, fun γ h => U.arrGt_2 γ (le h), fun γ h => U.intermediateFieldAlgebraicNumbers γ (le h), U.analyticAtGtPolynomial, U.imm, fun K k => by
    obtain ⟨K', a, b, c⟩ := U.proper K k
    refine ⟨⋃ q : U.Γ ⧸ Λ.subgroupOf U.Γ, submoduleInProof_13 (q.out⁻¹).1 '' K', Set.iUnion_subset fun q => Set.image_subset_iff.2 fun y h =>
      (U.intermediateFieldAlgebraicNumbers _ (q.out⁻¹).2 y (a h)).1, isCompact_iUnion fun q => b.image_of_continuousOn fun y h =>
        ((exactsSubmoduleIdentity G y).2 _ (U.arrGt_2 _ (q.out⁻¹).2 y (a h))).1.continuousAt.continuousWithinAt, fun y h h' => ?_⟩
    obtain ⟨γ, i, j⟩ := c y h h'
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf U.Γ) ⟨γ, i⟩
    refine ⟨_, Λ.inv_mem s.2, Set.mem_iUnion.2 ⟨QuotientGroup.mk ⟨γ, i⟩, _, j, ?_⟩⟩
    rw [← (((exactsSubmoduleIdentity G y).2 γ (U.arrGt_2 γ i y h)).2.2.2 _).2, e]
    simp⟩
  let V' : IooCarrierCondition G (Option m) := ⟨Λ, U.Ω, fun v o => o.elim (φ v) (U.x v), U.isOpen, V.arrGt_2, fun γ h y i =>
    ⟨(V.intermediateFieldAlgebraicNumbers γ h y i).1, by rw [inv γ h y i, (U.intermediateFieldAlgebraicNumbers γ (le h) y i).2]⟩, fun y i => analyticAt_pi_iff.2
      (Option.rec (analyticAtGtPolynomial y i) (analyticAt_pi_iff.1 (U.analyticAtGtPolynomial y i))), fun y i => (U.imm y i).elim fun f h => ⟨some ∘ f, h⟩, fun K k =>
    (V.proper _ (k.image (continuous_pi fun j => continuous_apply (some j)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun y i j => h.2.2 y i ⟨_, j, rfl⟩⟩⟩
  exact ⟨V', rfl, rfl, rfl, evalIdentity_18 V' fill (some ∘ f) hc hvImpl hf
    (Option.rec (isAlgebraicInProof_11 V f hZImpl hc hvImpl hf analyticAtGtPolynomial inv ht) (coeffNeEval elimCondition_9 fderivGtInlInr hcoordEach_7 fillFillHnorm hscalarInProof_2 G m U P f hZImpl))⟩
end PureShimura.MonodromyFramework.P
