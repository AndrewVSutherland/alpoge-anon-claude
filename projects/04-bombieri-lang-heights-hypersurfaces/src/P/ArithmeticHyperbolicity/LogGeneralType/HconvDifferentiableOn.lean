import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic.Log

variable {N n : ℕ}

private theorem spaceGtMatrix_2 {m : ℕ} (M : Space N →ₗ[ℂ] Space m) :
    Differentiable ℂ fun B : Fin m → Space N => (Matrix.of fun a b => M (B b) a).det := by
  have hM : ∀ a b, Differentiable ℂ fun B : Fin m → Space N => M (B b) a := fun a b =>
    (differentiable_apply a).comp ((LinearMap.toContinuousLinearMap M).differentiable.comp (differentiable_apply b))
  have hprodImpl : ∀ (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)),
      Differentiable ℂ fun B : Fin m → Space N => ∏ i ∈ s, M (B i) (σ i) := by
    intro σ s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hM _ _).mul ih
  simp only [Matrix.det_apply, Matrix.of_apply]
  exact Differentiable.fun_sum fun σ _ => (hprodImpl σ Finset.univ).const_smul _

private theorem linearIndependentIffMatrix {m : ℕ} (M : Space N →ₗ[ℂ] Space m)
    {J B : Fin m → Space N} (hJImpl : (Matrix.of fun a b => M (J b) a).det ≠ 0)
    (hB : ∀ b, B b ∈ Submodule.span ℂ (Set.range J)) :
    LinearIndependent ℂ B ↔ (Matrix.of fun a b => M (B b) a).det ≠ 0 := by
  have key : ∀ A : Fin m → Space N,
      LinearIndependent ℂ (fun b => M (A b)) ↔ (Matrix.of fun a b => M (A b) a).det ≠ 0 := by
    intro A
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
    rfl
  have hAlgebraicIndependentIdentity := (key J).2 hJImpl
  rw [← key]
  refine ⟨fun hBi => hBi.map ?_, fun h => h.of_comp M⟩
  rw [Submodule.disjoint_def]
  intro v hvImpl hZInProof
  have hSubmoduleIdentity_5 : v ∈ Submodule.span ℂ (Set.range J) := Submodule.span_le.2 (Set.range_subset_iff.2 hB) hvImpl
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hSubmoduleIdentity_5
  have hsum : ∑ i, w i • M (J i) = 0 := by simpa [map_sum, map_smul] using hZInProof
  have hw := Fintype.linearIndependent_iff.1 hAlgebraicIndependentIdentity w hsum
  simp [hw]

private theorem differentiableIff_2 (hclosedInProof_3 : ConeIsCompactCondition) (sigmaInProof_5 : PairPtsCondition) (C : Pair N n)
    {y₀ : Space N} (hy₀ : y₀ ∈ C.pts) :
    ∃ G : Space N → ℂ, Differentiable ℂ G ∧ ∀ᶠ y in 𝓝[C.pts] y₀, (y ∈ C.valuationBound_6 ↔ G y ≠ 0) := by
  obtain ⟨-, -, hcone⟩ := hclosedInProof_3 N n C.toCone
  obtain ⟨-, ⟨V, hV⟩, -, hchart, hcover⟩ := hcone y₀ hy₀
  obtain ⟨χ, hχ, hJ0Impl, hJImpl⟩ := hchart V hV
  have hValueEqZero_20 : χ 0 = y₀ := by simpa [spaceInProof] using congrFun hJ0Impl 0
  obtain ⟨⟨c₀, hc₀⟩, -⟩ := sigmaInProof_5 N n C y₀ hy₀
  have hAlgebraicIndependentIdentity : LinearIndependent ℂ (spaceInProof χ 0) := hJ0Impl ▸ hV.2.2
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ (spaceInProof χ 0))
    (LinearMap.ker_eq_bot'.2 fun w hw => funext (Fintype.linearIndependent_iff.1 hAlgebraicIndependentIdentity w
      (by simpa [Fintype.linearCombination_apply] using hw)))
  set Φ : (Fin (n + 1) → Space N) → ℂ := fun B => (Matrix.of fun a b => M (B b) a).det with hΦ
  have hNatDegreeLeG : Differentiable ℂ Φ := spaceGtMatrix_2 M
  have mvPowerSeriesConstantCoeff_4 : Φ (spaceInProof χ 0) ≠ 0 := by
    have h1 : (Matrix.of fun a b => M (spaceInProof χ 0 b) a) = 1 := by
      ext a b
      have h := LinearMap.congr_fun hM (Pi.single b 1)
      simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
        LinearMap.id_apply] at h
      simp [h, Matrix.one_apply, Pi.single_apply]
    simp [hΦ, h1]
  have hJcImpl : ContinuousAt (spaceInProof χ) 0 := by
    refine continuousAt_pi.2 (Fin.cases ?_ fun j => ?_)
    · simpa [spaceInProof] using hχ.continuousAt
    · simp only [spaceInProof, Fin.cons_succ]
      exact hχ.fderiv.continuousAt.clm_apply continuousAt_const
  have hW : ∀ᶠ t in 𝓝 (0 : Space n), Φ (spaceInProof χ t) ≠ 0 ∧ C.OrthonormalCondition (χ t) (spaceInProof χ t) :=
    ((hNatDegreeLeG.continuous.continuousAt.comp hJcImpl).eventually_ne mvPowerSeriesConstantCoeff_4).and hJImpl
  have valuationAlgebraMap_5 := hcover χ 0 hχ hValueEqZero_20 hJImpl _ hW
  set F : Space N → Fin (n + 1) → Space N := fun y => Fin.cons y fun j => sumEqRange C.field y (c₀ j) with hF
  have aevalEqEvalEval : ∀ p : MvPolynomial (Fin N) ℂ, Differentiable ℂ fun y : Space N => MvPolynomial.eval y p :=
    fun p => differentiableOn_univ.1 (AnalyticOnNhd.eval_mvPolynomial p).differentiableOn
  have finiteDimensionalInProof_43 : Differentiable ℂ F := by
    refine differentiable_pi.2 (Fin.cases ?_ fun j => ?_)
    · simp [hF]
    · simp only [hF, Fin.cons_succ]
      exact differentiable_pi.2 fun l =>
        Differentiable.fun_sum fun i _ => (differentiable_const _).mul (aevalEqEvalEval _)
  have hAevalEqAlgebraMap_3 : ∀ᶠ y in 𝓝 y₀, LinearIndependent ℂ (C.finrankEqLogHeight y c₀) := by
    have hcont : Continuous fun y => C.finrankEqLogHeight y c₀ := by
      refine continuous_pi (Fin.cases ?_ fun j => ?_)
      · simp only [Pair.finrankEqLogHeight, Fin.cons_zero]
        exact continuous_pi fun a => MvPolynomial.continuous_eval _
      · simp only [Pair.finrankEqLogHeight, Fin.cons_succ]
        exact continuous_pi fun l =>
          continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)
    exact hcont.continuousAt.eventually hc₀.2.eventually
  refine ⟨fun y => Φ (F y), hNatDegreeLeG.comp finiteDimensionalInProof_43, ?_⟩
  filter_upwards [valuationAlgebraMap_5, nhdsWithin_le_nhds hAevalEqAlgebraMap_3, self_mem_nhdsWithin] with y ⟨t, ⟨hDt, hFtImpl⟩, c, hyc⟩ hli hy
  have hSLeUniv := C.fibre y hy
  have htan : ∀ b, C.EqnCondition y (F y b) := by
    refine Fin.cases ?_ fun j => ?_
    · obtain ⟨c', hc', -⟩ := hSLeUniv.2.2.2.1
      have h := hSLeUniv.1 c'
      rw [hc'] at h
      exact h
    · exact hSLeUniv.1 (c₀ j)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (by simp [hyc])
  have hspanImpl : ∀ b, F y b ∈ Submodule.span ℂ (Set.range (spaceInProof χ t)) := fun b => by
    have h1 : C.EqnCondition (χ t) (F y b) := by
      have h := ((hcone y hy).1 c⁻¹ (inv_ne_zero hc)).2 _ (htan b)
      have h' : c⁻¹ • y = χ t := by rw [hyc, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rwa [h'] at h
    exact (hcone (χ t) hFtImpl.1).2.2.1 _ hFtImpl _ h1
  rw [((sigmaInProof_5 N n C y hy).2.1 c₀ ⟨hy, hli⟩).2]
  show C.OrthonormalCondition y (F y) ↔ Φ (F y) ≠ 0
  rw [← linearIndependentIffMatrix M hDt hspanImpl]
  exact ⟨fun h => h.2.2, fun h => ⟨hy, htan, h⟩⟩

private theorem mLeNorm_2 {f : ℕ → ℂ → ℂ} {z₀ w : ℂ} {ρ m : ℝ} (hρ : 0 < ρ)
    (hf : ∀ᶠ i in atTop, DifferentiableOn ℂ (f i) (closedBall z₀ ρ) ∧ (∀ z ∈ closedBall z₀ ρ, f i z ≠ 0) ∧
      ∀ z ∈ sphere z₀ ρ, m ≤ ‖f i z‖)
    (hlim : Tendsto (fun i => f i z₀) atTop (𝓝 w)) : m ≤ ‖w‖ := by
  refine ge_of_tendsto hlim.norm ?_
  filter_upwards [hf] with i ⟨hd, hNeInProof, hs⟩
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (norm_nonneg _)
  have hinv : DiffContOnCl ℂ (fun z => (f i z)⁻¹) (ball z₀ ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z₀ hρ.ne']
    exact hd.inv hNeInProof
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv (C := m⁻¹)
    (fun z hz => by
      rw [frontier_ball z₀ hρ.ne'] at hz
      rw [norm_inv]
      exact inv_anti₀ hm (hs z hz))
    (subset_closure (mem_ball_self hρ))
  rw [norm_inv] at hle
  exact (inv_le_inv₀ (norm_pos_iff.2 (hNeInProof z₀ (mem_closedBall_self hρ.le))) hm).1 hle

private theorem valuationBoundNotMem (hclosedInProof_3 : ConeIsCompactCondition) (sigmaInProof_5 : PairPtsCondition)
    (C : Pair N n) {X : ℕ → ℂ → Space N} {Y : ℂ → Space N} (hX : ∀ i, C.DifferentiableOnBallCondition (X i))
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) (differentiableOnBall_3 : DifferentiableOn ℂ Y (ball 0 1))
    (hBallMembership_10 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.pts) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (∀ᶠ z in 𝓝 z₀, Y z ∈ C.valuationBound_6) ∨ ∀ᶠ z in 𝓝 z₀, Y z ∉ C.valuationBound_6 := by
  obtain ⟨G, hG, hDifferentiableIff⟩ := differentiableIff_2 hclosedInProof_3 sigmaInProof_5 C (hBallMembership_10 z₀ hz₀)
  obtain ⟨ε, hε, hMaxEqBy_11⟩ := Metric.mem_nhdsWithin_iff.1 hDifferentiableIff
  have hLocGt : ContinuousAt Y z₀ := differentiableOnBall_3.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)
  obtain ⟨r', hr', hHrMetric⟩ := Metric.mem_nhds_iff.1
    (Filter.Eventually.and (isOpen_ball.mem_nhds hz₀ : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : ℂ) 1)
      (hLocGt (ball_mem_nhds (Y z₀) (half_pos hε))))
  set r := r' / 2 with aevalCoeff_6
  have hr : 0 < r := half_pos hr'
  have hsub : ∀ z ∈ closedBall z₀ r, z ∈ ball (0 : ℂ) 1 ∧ Y z ∈ ball (Y z₀) (ε / 2) := fun z hz =>
    hHrMetric (closedBall_subset_ball (half_lt_self hr') hz)
  have hunif : TendstoUniformlyOn X Y atTop (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv _ (fun z hz => (hsub z hz).1)
      (isCompact_closedBall _ _)
  have hiff : ∀ y ∈ C.pts, dist y (Y z₀) < ε → (y ∈ C.valuationBound_6 ↔ G y ≠ 0) := fun y hy hd => hMaxEqBy_11 ⟨hd, hy⟩
  have hValuationBoundIdentity_13 : ∀ z ∈ closedBall z₀ r, (Y z ∈ C.valuationBound_6 ↔ G (Y z) ≠ 0) := fun z hz =>
    hiff _ (hBallMembership_10 z (hsub z hz).1) ((mem_ball.1 (hsub z hz).2).trans (half_lt_self hε))
  have hClosedBallEqBy : AnalyticAt ℂ (fun z => G (Y z)) z₀ :=
    (hG.comp_differentiableOn differentiableOnBall_3).analyticAt (isOpen_ball.mem_nhds hz₀)
  rcases hClosedBallEqBy.eventually_eq_zero_or_eventually_ne_zero with h0 | hNeInProof
  · right
    filter_upwards [h0, closedBall_mem_nhds z₀ hr] with z hz hzr
    rw [hValuationBoundIdentity_13 z hzr]
    simpa using hz
  left
  suffices hG0Impl : G (Y z₀) ≠ 0 by
    filter_upwards [(hG.continuous.continuousAt.comp hLocGt).eventually_ne hG0Impl, closedBall_mem_nhds z₀ hr]
      with z hz hzr
    exact (hValuationBoundIdentity_13 z hzr).2 hz
  obtain ⟨δ, hδ, hSubIdentity_11⟩ := Metric.mem_nhdsWithin_iff.1 hNeInProof
  set ρ := min (δ / 2) r with faInProof_2
  have hρ : 0 < ρ := lt_min (half_pos hδ) hr
  have hSphereMembership_2 : ∀ z ∈ sphere z₀ ρ, G (Y z) ≠ 0 := by
    intro z hz
    have hzρ : dist z z₀ = ρ := mem_sphere.1 hz
    refine hSubIdentity_11 ⟨?_, ?_⟩
    · rw [mem_ball, hzρ]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro h
      rw [mem_singleton_iff.1 h, dist_self] at hzρ
      exact hρ.ne hzρ
  have hρr : closedBall z₀ ρ ⊆ closedBall z₀ r := closedBall_subset_closedBall (min_le_right _ _)
  have hcont : ContinuousOn (fun z => ‖G (Y z)‖) (sphere z₀ ρ) :=
    (hG.continuous.comp_continuousOn (differentiableOnBall_3.continuousOn.mono fun z hz =>
      (hsub z (hρr (sphere_subset_closedBall hz))).1)).norm
  obtain ⟨w, hw, hIsCompactSphereExistsIsMinOn⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρ.le) hcont
  set m := ‖G (Y w)‖ with hMulEqUnits
  have hm : 0 < m := norm_pos_iff.2 (hSphereMembership_2 w hw)
  have hIdealIdentityNotMem : UniformContinuousOn G (closedBall (Y z₀) ε) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hG.continuous.continuousOn
  obtain ⟨η, hη, hMetricUniformContinuousOnIff⟩ := Metric.uniformContinuousOn_iff.1 hIdealIdentityNotMem (m / 2) (half_pos hm)
  have aevalInProof_80 := Metric.tendstoUniformlyOn_iff.1 hunif (min η (ε / 2)) (lt_min hη (half_pos hε))
  have hkeyImpl : m / 2 ≤ ‖G (Y z₀)‖ := by
    refine mLeNorm_2 (f := fun i z => G (X i z)) hρ ?_
      ((hG.continuous.tendsto _).comp (hconv.tendsto_at hz₀))
    filter_upwards [aevalInProof_80] with i hi
    have singleInProof_50 : ∀ z ∈ closedBall z₀ r, dist (X i z) (Y z₀) < ε := fun z hz =>
      calc dist (X i z) (Y z₀) ≤ dist (X i z) (Y z) + dist (Y z) (Y z₀) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          gcongr
          · rw [dist_comm]; exact (hi z hz).trans_le (min_le_right _ _)
          · exact mem_ball.1 (hsub z hz).2
        _ = ε := add_halves ε
    refine ⟨hG.comp_differentiableOn ((hX i).1.mono fun z hz => (hsub z (hρr hz)).1), fun z hz => ?_,
      fun z hz => ?_⟩
    · have hinImpl := (hX i).2 z (hsub z (hρr hz)).1
      exact (hiff _ hinImpl.1 (singleInProof_50 z (hρr hz))).1 hinImpl
    · have hz' := hρr (sphere_subset_closedBall hz)
      have hd : dist (G (Y z)) (G (X i z)) < m / 2 :=
        hMetricUniformContinuousOnIff _ (mem_closedBall.2 ((mem_ball.1 (hsub z hz').2).le.trans (half_le_self hε.le))) _
          (mem_closedBall.2 (singleInProof_50 z hz').le) ((hi z hz').trans_le (min_le_left _ _))
      have mulRightInProof : m ≤ ‖G (Y z)‖ := hIsCompactSphereExistsIsMinOn hz
      have := norm_sub_norm_le (G (Y z)) (G (X i z))
      rw [← dist_eq_norm] at this
      linarith
  exact norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm) hkeyImpl)

theorem hconvDifferentiableOn : ArithmeticHyperbolicCondition_45 := by
  intro hclosedInProof_3 sigmaInProof_5 N n C X Y hX hconv hY0Impl hLogEqAddNonneg
  have differentiableOnBall_3 : DifferentiableOn ℂ Y (ball 0 1) :=
    hconv.differentiableOn (Eventually.of_forall fun i => (hX i).1) isOpen_ball
  have hBallMembership_10 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.pts := by
    intro z hz
    refine ⟨hY0Impl z hz, fun j => ?_⟩
    have h := ((MvPolynomial.continuous_eval (C.eqn j)).tendsto (Y z)).comp (hconv.tendsto_at hz)
    have h0 : ∀ i, MvPolynomial.eval (X i z) (C.eqn j) = 0 := fun i => ((hX i).2 z hz).1.2 j
    simp only [Function.comp_def, h0] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have hdich := fun z (hz : z ∈ ball (0 : ℂ) 1) =>
    valuationBoundNotMem hclosedInProof_3 sigmaInProof_5 C hX hconv differentiableOnBall_3 hBallMembership_10 hz
  refine ⟨differentiableOnBall_3, fun z hz => ?_⟩
  by_contra hznImpl
  have hzvImpl : ∀ᶠ w in 𝓝 z, Y w ∉ C.valuationBound_6 := (hdich z hz).resolve_left fun h => hznImpl h.self_of_nhds
  have hIsUnitIdentity_6 : ∀ᶠ w in 𝓝 (0 : ℂ), Y w ∈ C.valuationBound_6 :=
    (hdich 0 (mem_ball_self one_pos)).resolve_right fun h => h.self_of_nhds hLogEqAddNonneg
  obtain ⟨w, -, hwu, hwv⟩ := (convex_ball (0 : ℂ) 1).isPreconnected _ _ (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∈ C.valuationBound_6))
    (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∉ C.valuationBound_6)) (fun z hz => hdich z hz)
    ⟨0, mem_ball_self one_pos, hIsUnitIdentity_6⟩ ⟨z, hz, hzvImpl⟩
  exact (hwv : ∀ᶠ w in 𝓝 w, Y w ∉ C.valuationBound_6).self_of_nhds (hwu : ∀ᶠ w in 𝓝 w, Y w ∈ C.valuationBound_6).self_of_nhds

end Arithmetic.Hyperbolic.Log
