import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.SiegelModularVarieties.UniformizingMaps.MapsToBlocks
import P.MixedShimuraVarieties.MixedSiegelBounds.InfinitePlaceSymCondition

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.A
open Matrix Complex PureShimura PureShimura.L Filter Topology Metric SubmoduleFinAttributeCandData Module
open SiegelModularVarieties (idealMvPowerSeries_2 Pt)
open SiegelModularVarieties.SequenceOfBlowupsCondition (matrixInProof_34 sym isTranscendenceBasisEqTrdeg AnalyticOnNhdMatrixCondition matrixInProof_35 subringIdentity IsOpenConvConvexAnalyticOnNhdData subInProof_4 MvPolynomialEvalCondition_13 SubmoduleSubmonoidMatrixCondition_5 matrixIdentity_78 matrixIdentity_84 matrixEqZero_21 cardLeR)
open OptimalSubvarieties.UniformizingMaps (SubmoduleCondition_10)
variable {g r L M : ℕ} {B : SubmoduleFinAttributeCandData g} {G : AddSubmonoidAevalCondition B r L M}
theorem _root_.ModSpecTheory.infinitePlaceInProof_16 {infinitePlaceInProof : ℕ} (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (j : Jb) (atlas : OptimalSubvarieties.UniformizingMaps.InfinitePlaceSymCondition infinitePlaceInProof) (en : OptimalSubvarieties.UniformizingMaps.SubfieldAddSubmonoidCondition) (l1 : LieMinpolyIdentityCondition) (expLeNorm : IsOpenIsConnectedCondition_2) (logLeMul : SubgroupZModMinpolyIdentityCondition) (fullGam : BaseSubmonoidMatrixCondition) : ModSpecTheory.BaseMetricCondition infinitePlaceInProof := by
  classical
  intro g
  refine fun M ⟨hM, hd⟩ h3 r B κ _ θ 𝒯 hB z c₀ ⟨⟨hPowApply_4, m₁⟩, hPowApply_2, m₂, t₁, ht₁, ne⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, evalEqFderiv⟩ := atlas g M ⟨hM, hd⟩ r c₀.1
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have subIsSymm : ∀ t ∈ ball (0 : ℂ) 1, sym (isTranscendenceBasisEqTrdeg (z t).1) = (z t).1 := fun t ht => SiegelModularVarieties.SequenceOfBlowupsCondition.symIdentity_2 (m₁ t ht).1
  obtain ⟨Y, -, hY⟩ := evalEqFderiv (isTranscendenceBasisEqTrdeg (z 0).1) ((congrArg (· ∈ OptimalSubvarieties.detEqUniv g r) (subIsSymm 0 hz)).mpr (m₁ 0 hz))
    ((subIsSymm 0 hz).symm ▸ left_ne_zero_of_mul (h0 0 hz))
  obtain ⟨G, U, v₁, C, e₁, -, -, -, hU, f₂, f₁, hG⟩ := fullGam g r L M M B _ Y κ θ 𝒯 c₀.2 hM h3 hB _ ⟨m₁ 0 hz, m₂ 0 hz⟩ hY
    (right_ne_zero_of_mul (h0 0 hz))
  have bjImpl := fun t ht => G.c.bij.2 _ (m₂ t ht)
  let α : ℂ → MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField := fun t => Sum.elim (isTranscendenceBasisEqTrdeg (z t).1) (G.c.cd (z t).2)
  have pa : ∀ t ∈ ball (0 : ℂ) 1, G.mvPolynomialEqAeval (α t) = z t := fun t ht => Prod.ext (subIsSymm t ht) (bjImpl t ht).2.1
  obtain rfl : v₁ = α 0 := (Sum.elim_comp_inl_inr v₁).symm.trans (congrArg₂ Sum.elim
    ((SiegelModularVarieties.SequenceOfBlowupsCondition.symEqV _).symm.trans (congrArg (isTranscendenceBasisEqTrdeg ·.1) e₁))
    ((G.c.bij.1 _ (U.arrGt_2 1 (one_mem _) _ (C.sub C.mem)).2).2.symm.trans (congrArg (G.c.cd ·.2) e₁)))
  obtain ⟨A, hA⟩ := G.c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 G.c.op.2.2.2.1)
  have lin : ∀ p, ∃ P : MvPolynomial _ ℂ, ∀ t ∈ ball (0 : ℂ) 1, α t p = MvPolynomial.eval (contDiffAtEqFderiv (z t)) P := by
    rintro (p | p)
    · exact ⟨.X (.inl p.1), fun t _ => (MvPolynomial.eval_X (f := contDiffAtEqFderiv (z t)) (Sum.inl p.1)).symm⟩
    · refine ⟨∑ i, .C (LinearMap.toMatrix' A p i) * .X (.inr i), fun t ht => (congrFun (LinearMap.congr_fun hA _) p).symm.trans ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, contDiffAtEqFderiv, Sum.elim_inr, ← (bjImpl t ht).2.2]
      exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p
  have differentiableAtGtTop : SiegelModularVarieties.OpensDifferentiableAtToMulData fun t => contDiffAtEqFderiv (z t) := fun p => p.rec hPowApply_4 hPowApply_2
  have analyticAtGtPolynomial := fun p => (differentiableAtGtTop p).analyticOnNhd isOpen_ball
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht => analyticAt_pi_iff.2 fun p => (lin p).elim fun P e =>
    AnalyticOnNhd.congr isOpen_ball (fun t ht => AnalyticAt.aeval_mvPolynomial (analyticAtGtPolynomial · t ht) P) (fun t ht => (e t ht).symm) t ht
  obtain ⟨s, t, ρ, β, hP, ind⟩ := MonodromyFramework.submoduleMatrixElimCondition _ _ U α C (han 0 hz) fun h => ne ((pa _ ht₁).symm.trans ((congrArg G.mvPolynomialEqAeval
    (han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht₁)).trans e₁))
  have constantCoeffEqAdd : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  obtain ⟨u, hu, l, n1, n2Impl, toNNRealSubmodule⟩ := top a x j en logLeMul Y (ρ := min ρ 1) ⟨p0, hP.analyticOnNhdBall.mono constantCoeffEqAdd, hP.mem.mono_left constantCoeffEqAdd, hP.prodLeNorm.mono constantCoeffEqAdd, fun Q h =>
    (MonodromyFramework.submoduleMatrix_97 _).2 _ β (convex_ball _ _).isPreconnected hP.prodLeNorm hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.hBallGtInl p).imp fun _ x => ⟨x.1, fun w h => x.2 w (constantCoeffEqAdd h)⟩,
    fun p => (hP.coeffNeEval p).imp fun _ x => ⟨x.1, fun w h => x.2 w (constantCoeffEqAdd h)⟩,
    fun i j => (hP.hBallGt i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (constantCoeffEqAdd h)⟩⟩ (fun v h => ⟨(hU v h).1, (hU v h).2.1⟩) hG
  replace hu := ball_subset_ball (min_le_right _ _) hu
  let ev : (Unit → ℂ) →L[ℂ] ℂ := .proj ()
  obtain ⟨_, rfl, powBoundInProof_3⟩ := expLeNorm g r B Unit (ev ⁻¹' ball 0 1) (fun w => z (ev w)) {submoduleSubmodule l (G.mvPolynomialEqAeval (α u))} (isOpen_ball.preimage ev.continuous)
    (((convex_ball _ _).linear_preimage (ev.restrictScalars ℝ).toLinearMap).isConnected ⟨0, hz⟩)
    (fun w hw => (AnalyticAt.pi (analyticAtGtPolynomial · _ hw)).comp (ev.analyticAt w)) (Set.image_subset_iff.2 fun w hw => ⟨m₁ _ hw, m₂ _ hw⟩)
    (Set.countable_singleton _) (fun _ e => ⟨l, _, n1, e⟩) ⟨fun _ => u, hu, ((ev.continuous.tendsto fun _ => u).eventually
      (n2Impl.and (isOpen_ball.mem_nhds hu))).mono fun t ht => ⟨_, rfl, pa _ ht.2 ▸ ht.1⟩⟩
  obtain ⟨k1Impl, k2Impl, k3, -⟩ := (((l1 g r B).2 l _).2 n1).2.2.1 (z 0) (powBoundInProof_3 ⟨0, hz, rfl⟩)
  refine ⟨l, k1Impl, fun t ht => k2Impl.ge (powBoundInProof_3 ⟨fun _ => t, ht, rfl⟩), fun a' b ha hb => ?_⟩
  have : ∀ p, ∃ k, ∀ v ∈ U.Ω, U.x v (C.f p) = SiegelModularVarieties.F.totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) c₀ (G.mvPolynomialEqAeval v) k := by
    rintro (p | p)
    · obtain ⟨k, e⟩ := Y.cf p
      refine ⟨(k, c₀.2), fun v h => ?_⟩
      rw [f₁, e]
      exact (congrFun (hU v h).2.1 _).trans (((Y.rat _ (hU v h).1).2 k).trans (mul_div_mul_right _ _ (hU v h).2.2.1).symm)
    · obtain ⟨k, e⟩ := f₂ p
      refine ⟨(c₀.1, k), fun v h => ?_⟩
      rw [e]
      exact ((hU v h).2.2.2 k).trans (mul_div_mul_left _ _ (Y.rat _ (hU v h).1).1).symm
  choose f hf using this
  have algebraicIndependentNeZero : MvPolynomialEvalCondition_13 0 fun u (i : s) => Sum.elim (α u) (fun p => SiegelModularVarieties.F.totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) c₀ (z u) (f p)) i.1 := fun P hP' => by
    refine ind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    simpa only [hf _ _ (C.sub (hP.mem h2)), pa u h3] using h1
  have h1 := cardLeR s _ algebraicIndependentNeZero (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((a.G.f.conjInProof_17 _ _ a' _ α differentiableAtGtTop (fun p t ht => (analyticAt_pi_iff.1 (han t ht) p).differentiableAt.differentiableWithinAt) ha).2
      fun p => (lin p).elim fun P e => ⟨Polynomial.X - Polynomial.C P, ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩,
        fun t ht => by simp [e t ht]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := cardLeR s _ algebraicIndependentNeZero (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [Fintype.card_coe] at toNNRealSubmodule
  omega
end MixedShimura.A
end
