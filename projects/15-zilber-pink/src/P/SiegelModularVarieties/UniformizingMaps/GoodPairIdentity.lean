import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.HconnAnalyticAtSnd
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem germAtlas : SubmoduleMatrixSymConditionCondition := by
  intro n1 addLePow coreInProof_25 coreInProof_28 coreInProof_31 coreInProof_4 b1Impl coreInProof_19 coreInProof_26 symInProof_6 germ atlas fin g
  classical
  obtain ⟨M₀, hM0Impl, hlev⟩ := atlas g
  refine ⟨M₀, hM0Impl, fun M hM hd r T c₀ ⟨differentiableAtGtTop, hs⟩ ⟨t1, ht1Impl, hNeInProof⟩ h0 => ?_⟩
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := hlev M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (isTranscendenceBasisEqTrdeg (T t)) = T t := fun t ht => symIdentity_2 (hs t ht).1
  set α : ℂ → submoduleInProof_9 (g + r) := fun t => isTranscendenceBasisEqTrdeg (T t) with hα
  have hMatrixGt_2 : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ detEqUniv g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (differentiableAtGtTop p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (hMatrixGt_2 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : submonoidMatrix Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : FullImpl Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.powDvdIdeal, Y.full.isTranscendenceBasisEqTrdeg⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := addLePow _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht1Impl
    exact hNeInProof (by rw [← hsym _ ht1Impl, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := coreInProof_25 _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := coreInProof_28 _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, hdetImpl, honeImpl, hCore_33, isLeftInProof_7⟩ := coreInProof_4 _ _ s t Y.U _ C α ρ a X
  have h6Impl := coreInProof_31 _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨primrecGtUnpair, hu2, hsum, hMulIdentity_16, hmem⟩ := b1Impl _ _ X.c a X.Δ X.D X.constantCoeffEqAlgebraMap hcan hdetImpl honeImpl hCore_33
  have hw0 : a primrecGtUnpair ∈ X.D := X.constantCoeffEqAlgebraMap.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a primrecGtUnpair), w ∈ X.D := X.constantCoeffEqAlgebraMap.isOpenInProof.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 primrecGtUnpair, u ∈ X.Δ := X.constantCoeffEqAlgebraMap.isOpen.mem_nhds hu2
  have hG : C.G = C.subgroupInProof_15 := funext fun v => by simp [submonoidMatrix.G, hF.all.2]
  have hc : (fun w => 1 * X.idealIdentity w * (C.subgroupInProof_15 (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : AnalyticOnNhdMatrixCondition ℂ X.idealIdentity {a primrecGtUnpair} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.measureInProof_7 i j _ hw0
  have hvImpl : ∀ i : t, ev (sym (α primrecGtUnpair)) (subringIdentity X.c (.inr i) (a primrecGtUnpair)) = 0 := fun i => by
    have hz := (h6Impl _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [isLeftInProof_7 _ hw0 _ hz.2, ← (X.val primrecGtUnpair hu2).1]
    exact coreInProof_19 _ _ X.idealIdentity X.σ _ _ hg0 (X.analyticOnNhdInProof_5 _ hw0) (hD.mono fun w hw => (h6Impl w hw).2.1) (X.eventuallyAllMemMem _ hw0).2.1 hz.1
  obtain ⟨E, hE, logHeightLeFinrank⟩ := coreInProof_26 _ s t (sym (α primrecGtUnpair)) (fun i => subringIdentity X.c i (a primrecGtUnpair))
    (fun i => deriv (fun t => a t i) primrecGtUnpair) hvImpl hsum (X.matrixEqExp primrecGtUnpair hu2)
  have hdn : SubmoduleCondition_10 X.c (a primrecGtUnpair) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ hkerImpl
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have addBoundCls := (X.constantCoeffEqAlgebraMap.analyticAtGtPolynomial primrecGtUnpair hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 primrecGtUnpair, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, addBoundCls.eventually hkerImpl, addBoundCls.eventually hψ.eventually_analyticAt] with u hu hk hIsUnitEqMatrix
      have hau := (X.constantCoeffEqAlgebraMap.analyticAtGtPolynomial u hu).differentiableAt
      refine ⟨hIsUnitEqMatrix.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u hIsUnitEqMatrix.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← matrixIdentity_78 (fun i j => (hcan i j _ (X.constantCoeffEqAlgebraMap.maps hu)).differentiableAt) hau,
        matrixIdentity_84 (Filter.mem_of_superset (X.constantCoeffEqAlgebraMap.isOpen.mem_nhds hu) honeImpl), matrixEqZero_21]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 primrecGtUnpair, ψ (a u) - ψ (a primrecGtUnpair) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a primrecGtUnpair) ε) (fun w => ψ w - ψ (a primrecGtUnpair)) a primrecGtUnpair isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a primrecGtUnpair)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [subInProof_4, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.constantCoeffEqAlgebraMap.ind primrecGtUnpair hu2) ((addBoundCls.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have hend := fin g r _ _ Y.U _ C X.Q X.D (a primrecGtUnpair) X.s X.idealIdentity 1 Y.mu hF
    ⟨⟨X.constantCoeffEqAlgebraMap.isOpenInProof, X.constantCoeffEqAlgebraMap.conv, hw0⟩, ⟨X.qDvdAeval, X.measureInProof_7⟩, fun w hw => ⟨⟨(X.aevalNeEval w hw).1, C.sub (X.eventuallyAllMemMem w hw).1, fun j => by
      have := (X.aevalNeEval w hw).2 j
      rw [← (h6Impl w hw).1] at this
      exact this⟩, (X.eventuallyAllMemMem w hw).2.1⟩, by rw [Matrix.one_mul, X.valuationBound_9 primrecGtUnpair hu2, ← hG]; exact (X.val primrecGtUnpair hu2).2.2⟩
  simp only [hc] at hend
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, hsecImpl, hmdImpl⟩ := hend hdn hMulIdentity_16 hmem
  rw [X.valuationBound_9 primrecGtUnpair hu2] at hmdImpl
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : inrIdentitySubmodule (g + r) (s ⊕ t) (nonUnitalSubalgebra (g + r) × nonUnitalSubalgebra (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, hsecImpl _ (X.constantCoeffEqAlgebraMap.maps hu), congrArg sym (X.valuationBound_9 u hu)⟩
  obtain ⟨hNormalIdentity, hsub, -⟩ := hn.inlEqMvPolynomial _ (hB primrecGtUnpair hu2)
  have g1 := (germ g r 𝔩 (sym (α primrecGtUnpair))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.analyticOnNhdBall
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) primrecGtUnpair (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α primrecGtUnpair))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han hMatrixGt_2 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨k1Impl, k2Impl, k3⟩ := (symInProof_6 g r 𝔩 _ hNormalIdentity).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at k1Impl k2Impl k3
  refine ⟨𝔩, k1Impl, fun u hu => by rw [k2Impl, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have linearIndependentInProof_55 : MvPolynomialEvalCondition_13 0 fun u (i : s) => Sum.elim (α u) (fun p => F.totalDegreeEqAeval (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.totalDegreeEqAeval (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := cardLeR s _ linearIndependentInProof_55 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := cardLeR s _ linearIndependentInProof_55 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := hmdImpl E logHeightLeFinrank
  rw [Fintype.card_coe] at hE
  omega

theorem containsSpecialLinearIff {g r M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} {x : elimAddCases g r M → ℂ} (h : subalgebraMvPolynomial 𝒯 x) :
    ∃ 𝒰 : Finset (elimAddCases g r M), ContainsSpecialLinearImpl 𝒯 𝒰 ∧ ∀ k, k ∈ 𝒰 ↔ x k ≠ 0 := by
  classical
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  refine ⟨Finset.univ.filter fun k => x k ≠ 0, ⟨⟨T, hT, fun c hc => ?_⟩, fun o => (h2 o).imp fun c hc => ?_⟩,
    fun k => by simp⟩
  · simpa using Finset.prod_ne_zero_iff.1 h1 c hc
  · simpa using hc

theorem prodNeZeroIffImp {g r M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} {𝒰 : Finset (elimAddCases g r M)} (h : ContainsSpecialLinearImpl 𝒯 𝒰)
    {x : elimAddCases g r M → ℂ} (hx : ∏ k ∈ 𝒰, x k ≠ 0) : subalgebraMvPolynomial 𝒯 x := by
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  rw [Finset.prod_ne_zero_iff] at hx
  exact ⟨⟨T, hT, Finset.prod_ne_zero_iff.2 fun c hc => hx _ (h1 c hc)⟩, fun o => (h2 o).imp fun c hc => hx _ hc⟩

theorem goodPairIdentity : ToBlocksCondition_2 := by
  intro good symInProof_5 submoduleInProof_8 cl exactsSubmoduleIdentity pairIdentity_2 mulNotMemNonunits root subringCondition goodSubmodule_2 least g
  obtain ⟨M₀, hM0Impl, hlev⟩ := good g
  refine ⟨M₀, hM0Impl, fun M hM hd r W hW => ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := hlev M hM hd
  have hB := submoduleInProof_8 g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ detEqUniv g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, coefficientNormInProof⟩ := hW.2.1
  obtain ⟨𝒰, hbig, h𝒰⟩ := containsSpecialLinearIff (hB.off T1 (hWs _ coefficientNormInProof))
  obtain ⟨c₀, hc₀⟩ := hbig.2 none
  obtain ⟨U, ⟨hΓ, mvPowerSeriesPderiv, hx⟩, hU, -⟩ := (mulNotMemNonunits g r M c 𝒯 hG).2 𝒰 hbig _ hc₀
  obtain ⟨hhom, hprime⟩ := pairIdentity_2 _ _ (detEqUniv g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, hWeightedHomogeneousComponent⟩ := (symInProof_5 g r).2.1
  obtain ⟨P, hP, hZImpl, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (hWeightedHomogeneousComponent T1 (hWs _ coefficientNormInProof)).1).2.2.2 x (prodNeZeroIffImp hbig hx0)
    rw [(hWeightedHomogeneousComponent T1 (hWs _ coefficientNormInProof)).2.1] at this
    exact this hrel) W hW ⟨T1, coefficientNormInProof, hWs _ coefficientNormInProof, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have hSymIdentity : ∀ T ∈ elimCard_4 (detEqUniv g r) (co M) 𝒰, isTranscendenceBasisEqTrdeg T ∈ U.Ω ∧ U.x (isTranscendenceBasisEqTrdeg T) = elimCard_2 (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [mvPowerSeriesPderiv, hx, Set.mem_preimage]
    simp only [symIdentity_2 h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, submoduleZMod_126⟩ := subringCondition _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := hZImpl hz
    exact ⟨_, (hSymIdentity T hT).1, (hSymIdentity T hT).2⟩
  have hBaseEqHCsubN : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ elimCard_4 (detEqUniv g r) (co M) 𝒰 := fun p hp => by
    have := hBaseEqHCsubN p hp
    rwa [mvPowerSeriesPderiv] at this
  have hxp : ∀ v, U.x v = elimCard_2 (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := goodSubmodule_2 g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.baseVarInProof_4 γ (hle hγ)).1,
    fun p hp => hU.mem _ (hBaseEqHCsubN p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, mvPowerSeriesConstantCoeff_4⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at mvPowerSeriesConstantCoeff_4
  have hBMemW : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.inlEqMvPolynomial T hT).1, (hn.inlEqMvPolynomial T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hBMemW p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, hBMemW p hp, (mvPowerSeriesConstantCoeff_4 _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (mvPowerSeriesConstantCoeff_4 _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := submoduleZMod_126 _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (hBaseEqHCsubN p hp) _ (hSymIdentity T h3).1 (hpx.trans (hSymIdentity T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((exactsSubmoduleIdentity _ _).2 γ (U.arrGt_2 γ hγ _ (hBaseEqHCsubN p hp))).2.1, ← hh, symIdentity_2 (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.intermediateFieldAlgebraicNumbers _ (h1 j)).2.1⟩, h2⟩

end OptimalSubvarieties.UniformizingMaps
