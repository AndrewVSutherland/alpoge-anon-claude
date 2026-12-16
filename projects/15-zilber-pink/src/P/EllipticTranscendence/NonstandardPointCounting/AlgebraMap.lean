import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg
import P.EllipticTranscendence.NonstandardPointCounting.TowerConstants
import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase
import P.EllipticTranscendence.NonstandardPointCounting.Slice
import P.EllipticTranscendence.NonstandardPointCounting.EmbZeta

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.GL

theorem analyticAtInProof_13 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E →ₗ[ℂ] ℂ) {u : ℂ → E} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem analyticAtGt_47 {PrimrecPredEncCondition ℓ : ℕ} (j : Fin PrimrecPredEncCondition) {u : ℂ → X PrimrecPredEncCondition ℓ} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := analyticAtInProof_13 ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin PrimrecPredEncCondition → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this

theorem mvPolynomialIdentity_131 {σ : Type} {P : MvPolynomial σ ℂ} {a b : σ → ℂ}
    (h : ∀ i ∈ P.vars, a i = b i) : MvPolynomial.eval a P = MvPolynomial.eval b P := by
  show MvPolynomial.eval₂ (RingHom.id ℂ) a P = MvPolynomial.eval₂ (RingHom.id ℂ) b P
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  exact h i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨c, MvPolynomial.mem_support_iff.2 hc, hi⟩)

theorem isClosedSubsetEq {φ : ℂ → ℂ} (hφ : ContinuousAt φ 0) {R : Set ℂ} (hR : R.Finite)
    (h : ∀ᶠ u in 𝓝 (0 : ℂ), φ u ∈ R) : ∀ᶠ u in 𝓝 (0 : ℂ), φ u = φ 0 := by
  have hc : IsClosed (R \ {φ 0}) := (hR.subset Set.sdiff_subset).isClosed
  have ho : (R \ {φ 0})ᶜ ∈ 𝓝 (φ 0) := hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [h, hφ.preimage_mem_nhds ho] with u h1 h2
  by_contra hNeInProof
  exact h2 ⟨h1, hNeInProof⟩

theorem mvPolynomialIdentity_160 {n : ℕ} (j : ContinuousDifferentiableCondition n) (c : ContinuousDifferentiableCondition n → ℂ) (P : MvPolynomial (ContinuousDifferentiableCondition n) ℂ) :
    (MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P).coeff (P.degreeOf j) = MvPolynomial.eval c (mvPolynomialInProof_290 j P) := by
  have e1 : MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P = ∑ μ ∈ P.support, MvPolynomial.aeval (fun e => if e = j then
        (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e)) (MvPolynomial.monomial μ (P.coeff μ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [e1, Polynomial.finsetSum_coeff]
  unfold mvPolynomialInProof_290
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j, (if i = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c i)) ^ μ i = Polynomial.C (∏ i ∈ Finset.univ.erase j, c i ^ μ i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_neg (Finset.ne_of_mem_erase hi), map_pow]
  have h2 : ∏ i ∈ Finset.univ.erase j, c i ^ (Finsupp.update μ j 0) i =
      ∏ i ∈ Finset.univ.erase j, c i ^ μ i :=
    Finset.prod_congr rfl fun i hi => by rw [Finsupp.update_apply, if_neg (Finset.ne_of_mem_erase hi)]
  rw [h1, h2, if_pos rfl, Finsupp.update_apply, if_pos rfl, pow_zero, one_mul,
    Polynomial.algebraMap_eq, mul_left_comm, ← Polynomial.C_mul, mul_comm,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h : μ j = P.degreeOf j
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

end

end UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

namespace UnlikelyIntersections.GL

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

theorem subgroupInProof_38 : UnlikelyIntersections.GL.subgroupInProof_6 := by
  intro D T N S g Λ Pm frameInProof hF
  obtain ⟨C, hz⟩ := hF.filterFrame
  filter_upwards [hF.encode, hz] with m xEmb hzmImpl
  obtain ⟨naturalInProof_46, laurentSeries, hζ, -⟩ := hzmImpl
  intro x hx y hy hy0 logHeightLeFinrank hnc hH
  have hx' : frameInProof.emb m x ∈ frameInProof.toRingHomInProof S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (frameInProof.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  choose H hH0 hSumElim using hH
  have hA : ∀ᶠ s in 𝓝 (0 : ℂ), AnalyticAt ℂ y s := hy.eventually_analyticAt
  have hR : ∀ᶠ s in 𝓝 (0 : ℂ), SubgroupDetCondition_2 D (frameInProof.galInProof_2 m (y s)) (frameInProof.zeta m (y s)) := by
    filter_upwards [ht.eventually (xEmb _ hx'), logHeightLeFinrank] with s h1 h2
    exact h1 h2.1 h2.2
  have rpowNonneg_3 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ p : ContinuousDifferentiableCondition D.n × ContinuousDifferentiableCondition D.n,
      MvPolynomial.eval ![embInProof_2 (frameInProof.galInProof_2 m (y s)) p.1, embInProof_2 (frameInProof.galInProof_2 m (y s)) p.2] (H p.1 p.2) = 0 :=
    Filter.eventually_all.2 fun p => hSumElim p.1 p.2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and (hR.and rpowNonneg_3))
  have hNeInProof : ∃ s ∈ Metric.ball (0 : ℂ) ε, frameInProof.zeta m (y s) ≠ x.1 := by
    by_contra hcon
    push Not at hcon
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, hcon⟩)
  obtain ⟨s0, hs0, hS0NeNormPosIff⟩ := hNeInProof
  have hCompletionIdentityEqUnfold : 0 < ε / 2 := by linarith
  set r : ℂ := ((ε / 2 : ℝ) : ℂ) with hr
  have hrn : ‖r‖ = ε / 2 := by rw [hr, Complex.norm_real, Real.norm_of_nonneg hCompletionIdentityEqUnfold.le]
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hrn
    linarith
  have hmem : ∀ w ∈ Metric.ball (0 : ℂ) 2, r * w ∈ Metric.ball (0 : ℂ) ε := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, hrn]
    nlinarith [norm_nonneg w]
  have hyA : ∀ w ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ (fun w => y (r * w)) w := fun w hw =>
    AnalyticAt.comp (g := y) (f := fun w => r * w) (hball _ (hmem w hw)).1
      (analyticAt_const.mul analyticAt_id)
  have hz0Impl : frameInProof.zeta m (y (r * 0)) = x.1 := by rw [mul_zero, hy0, hF.hFrameIdentity_2 m x hx]
  refine ⟨fun w => frameInProof.galInProof_2 m (y (r * w)), fun w => frameInProof.zeta m (y (r * w)), ?_, ?_, hz0Impl, ?_, ?_, ?_⟩
  · intro i a b w hw
    have e : (fun w => frameInProof.galInProof_2 m (y (r * w)) i a b) = fun w =>
        (frameInProof.g0Impl m (i, a, b) : ℂ) + ((T m : ℝ) : ℂ) * (y (r * w)).1 (frameInProof.eg (i, a, b)) :=
      funext fun w => hF.hFrameIdentity m _ (i, a, b)
    rw [e]
    exact analyticAt_const.add (analyticAt_const.mul (analyticAtGt_47 _ (hyA w hw)))
  · intro i w hw
    have e : (fun w => frameInProof.zeta m (y (r * w)) i) = fun w => naturalInProof_46 i + ((LinearMap.proj i).comp laurentSeries) (y (r * w)) := by
      funext w
      rw [hζ]
      rfl
    rw [e]
    exact analyticAt_const.add (analyticAtInProof_13 _ (hyA w hw))
  · refine ⟨s0 / r, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_div, hrn]
      rw [Metric.mem_ball, dist_zero_right] at hs0
      rw [div_lt_iff₀ hCompletionIdentityEqUnfold]
      linarith
    · show frameInProof.zeta m (y (r * (s0 / r))) ≠ frameInProof.zeta m (y (r * 0))
      rw [mul_div_cancel₀ _ hr0, hz0Impl]
      exact hS0NeNormPosIff
  · intro w hw
    exact (hball _ (hmem w hw)).2.1
  · intro i i' a b a' b'
    exact ⟨H (i, a, b) (i', a', b'), hH0 _ _, fun w hw => (hball _ (hmem w hw)).2.2 ((i, a, b), (i', a', b'))⟩

end

end UnlikelyIntersections.GL

namespace UnlikelyIntersections.GL

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

theorem frameHS_3 : UnlikelyIntersections.GL.SubgroupModelCondition_3 := by
  intro subgroupInProof_13 D T N S g Λ Pm frameInProof k finiteIndexInProof_26 hT squarefreeCondition_2 hF hLc S' hS' containsSpecialLinearLog hEx
  set J0Impl := Finset.univ.image finiteIndexInProof_26 with hJ0Impl
  have hVarsSubsetInsert : ∀ᶠ m in filterInProof_5, ∀ j : ContinuousDifferentiableCondition D.n, j ∉ J0Impl → ((Pm j m).vars ⊆ insert j J0Impl ∧
      ∀ x ∈ S m, MvPolynomial.eval (toCInProof (g m x)) (mvPolynomialInProof_290 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ J0Impl
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := containsSpecialLinearLog
  obtain ⟨m, h1, h2, h3, h4, h5, h6Impl⟩ := ((subgroupInProof_13 D T N S g Λ Pm frameInProof hF).and (squarefreeCondition_2.and (hVarsSubsetInsert.and
    (hEx.and (hcard.and (frameFilterUpwards D T N S g Λ Pm frameInProof hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have hInlIdentity_13 := hS' m hx'
  unfold ModelEmbZetaZetaData.toRingHomInProof at hInlIdentity_13
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hInlIdentity_13
  obtain ⟨y, hyA, hy0, distInProof_13, complexInProof_25⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := embInProof_2 (frameInProof.galInProof_2 m (frameInProof.emb m x)) with hc
  have hcx : c = toCInProof (g m x) := by rw [hc, hF.hFrameEqToC m x hx]; rfl
  have hFrameIdentity_6 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ J0Impl, embInProof_2 (frameInProof.galInProof_2 m (y u)) e = c e := by
    filter_upwards [complexInProof_25] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.hFrameIdentity, hF.hFrameIdentity]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have hNormLeX : ∀ e : ContinuousDifferentiableCondition D.n, ∀ᶠ u in 𝓝 (0 : ℂ), embInProof_2 (frameInProof.galInProof_2 m (y u)) e = c e := by
    intro e
    by_cases he : e ∈ J0Impl
    · exact hFrameIdentity_6.mono fun u hu => hu e he
    · obtain ⟨hVarsSubsetUniv, hlc⟩ := h3 e he
      have hLeadingCoeffIdentity_2 := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with hQEqAdd
      have hQ : Q ≠ 0 := by
        intro h0
        apply hLeadingCoeffIdentity_2
        rw [← hcx, ← mvPolynomialIdentity_160, ← hQEqAdd, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => embInProof_2 (frameInProof.galInProof_2 m (y u)) e) 0 := by
        have : (fun u => embInProof_2 (frameInProof.galInProof_2 m (y u)) e) =
            fun u => (frameInProof.g0Impl m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (frameInProof.eg e) :=
          funext fun u => hF.hFrameIdentity m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have oneLeExpExp : ∀ᶠ u in 𝓝 (0 : ℂ), embInProof_2 (frameInProof.galInProof_2 m (y u)) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [complexInProof_25, hFrameIdentity_6] with u hu hJImpl
        obtain ⟨i0, hi0Impl⟩ := hF.hFrameEqMvPolynomial e
        have h0 : MvPolynomial.eval (embInProof_2 (frameInProof.galInProof_2 m (y u))) (Pm e m) = 0 := by
          rw [← hi0Impl]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, hQEqAdd, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply mvPolynomialIdentity_131
        intro i hi
        rcases Finset.mem_insert.1 (hVarsSubsetUniv hi) with h | h
        · subst h
          simp
        · by_cases hie : i = e
          · subst hie
            simp
          · simp only [if_neg hie, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (hJImpl i h).symm
      have := isClosedSubsetEq hφc (Polynomial.finite_setOfPred_isRoot hQ) oneLeExpExp
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have hgcImpl : ∀ᶠ u in 𝓝 (0 : ℂ), frameInProof.galInProof_2 m (y u) = frameInProof.galInProof_2 m (frameInProof.emb m x) := by
    filter_upwards [Filter.eventually_all.2 hNormLeX] with u hu
    funext i
    ext a b
    exact hu (i, a, b)
  apply (h2 x hx).2
  refine h1 x hx y hyA hy0 ?_ ?_ ?_
  · exact complexInProof_25.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have hyyImpl := h6Impl x hx y hyc hy0 ((complexInProof_25.and (hgcImpl.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.hFrameIdentity_2 m x hx]⟩)
    apply distInProof_13
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => frameInProof.emb m x) hyyImpl]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, hgcImpl.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

end

end UnlikelyIntersections.GL

namespace UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.GL

theorem finsuppUpdateApplyEq {n : ℕ} (j : ContinuousDifferentiableCondition n) {μ ν : ContinuousDifferentiableCondition n →₀ ℕ} (hj : μ j = ν j)
    (h : Finsupp.update μ j 0 = Finsupp.update ν j 0) : μ = ν := by
  ext i
  by_cases hi : i = j
  · subst hi
    exact hj
  · have := congrArg (fun f : ContinuousDifferentiableCondition n →₀ ℕ => f i) h
    simp only [Finsupp.update_apply, if_neg hi] at this
    exact this

theorem mvPolynomialNeZero_20 {n : ℕ} (j : ContinuousDifferentiableCondition n) {G : MvPolynomial (ContinuousDifferentiableCondition n) ℂ} (hG : G ≠ 0) :
    mvPolynomialInProof_290 j G ≠ 0 := by
  have hNeInProof : G.support.Nonempty := MvPolynomial.support_nonempty.2 hG
  obtain ⟨valueNeZero_2, hμ0, hsup⟩ := Finset.exists_mem_eq_sup G.support hNeInProof (fun μ => μ j)
  have hd : valueNeZero_2 j = G.degreeOf j := by rw [MvPolynomial.degreeOf_eq_sup, hsup]
  have hmem : valueNeZero_2 ∈ G.support.filter (fun μ => μ j = G.degreeOf j) := Finset.mem_filter.2 ⟨hμ0, hd⟩
  intro h0
  have hc := congrArg (fun q => q.coeff (Finsupp.update valueNeZero_2 j 0)) h0
  unfold mvPolynomialInProof_290 at hc
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single valueNeZero_2, MvPolynomial.coeff_monomial, if_pos rfl,
    MvPolynomial.coeff_zero] at hc
  · exact (MvPolynomial.mem_support_iff.1 hμ0) hc
  · intro μ hμ hne'
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hne'
    refine finsuppUpdateApplyEq j ?_ heq
    rw [(Finset.mem_filter.1 hμ).2, hd]
  · intro h
    exact absurd hmem h

theorem mvPolynomialSubsetVars {n : ℕ} (j : ContinuousDifferentiableCondition n) (G : MvPolynomial (ContinuousDifferentiableCondition n) ℂ) :
    (mvPolynomialInProof_290 j G).vars ⊆ G.vars.erase j := by
  unfold mvPolynomialInProof_290
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  refine Finset.biUnion_subset.2 fun μ hμ => ?_
  have hμs := (Finset.mem_filter.1 hμ).1
  by_cases hc : G.coeff μ = 0
  · rw [hc, map_zero]
    simp
  · rw [MvPolynomial.vars_monomial hc, Finsupp.support_update_zero]
    intro i hi
    rw [Finset.mem_erase] at hi ⊢
    exact ⟨hi.1, (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨μ, hμs, hi.2⟩⟩

theorem mvPolynomialLeTotalDegree_8 {n : ℕ} (j : ContinuousDifferentiableCondition n) (G : MvPolynomial (ContinuousDifferentiableCondition n) ℂ) :
    (mvPolynomialInProof_290 j G).totalDegree ≤ G.totalDegree := by
  unfold mvPolynomialInProof_290
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun μ hμ => ?_)
  have hμs := (Finset.mem_filter.1 hμ).1
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have h1 := Finsupp.sum_update_add μ j 0 (fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)
  have h2 := MvPolynomial.le_totalDegree hμs
  show (Finsupp.update μ j 0).sum (fun _ e => e) ≤ _
  omega

end

end UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

namespace UnlikelyIntersections.GL

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

theorem hcardMvPolynomial_2 : UnlikelyIntersections.GL.ModelSequenceOfBlowupsCondition_4 := by
  intro argInProof_15 D T N S g k J0Impl hT squarefreeCondition_2 containsSpecialLinearLog onePosInl_2 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := onePosInl_2
  let MvPolynomialIsHomogeneousCondition_30 : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j J0Impl ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (toCInProof (g m x)) G = 0
  let subalgebraInProof_8 : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ := fun j m =>
    if h : j ∉ J0Impl ∧ ∃ G, MvPolynomialIsHomogeneousCondition_30 j m G then h.2.choose else 0
  have monicInProof_33 : ∀ j, j ∉ J0Impl → ∀ᶠ m in filterInProof_5, MvPolynomialIsHomogeneousCondition_30 j m (subalgebraInProof_8 j m) := by
    intro j hj
    have hJImpl : FilterMvPolynomialCondition δ S g (insert j J0Impl) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine hJImpl.mono fun m hm => ?_
    have hh : j ∉ J0Impl ∧ ∃ G, MvPolynomialIsHomogeneousCondition_30 j m G := ⟨hj, hm⟩
    simp only [subalgebraInProof_8, dif_pos hh]
    exact hh.2.choose_spec
  have hdegImpl : ∀ e m, (subalgebraInProof_8 e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ J0Impl ∧ ∃ G, MvPolynomialIsHomogeneousCondition_30 e m G
    · simp only [subalgebraInProof_8, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [subalgebraInProof_8, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option (ContinuousDifferentiableCondition D.n) → ArgCarrier (X D.n 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ J0Impl →
        MvPolynomial.eval (toCInProof (g m x)) (mvPolynomialInProof_290 j (subalgebraInProof_8 j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ J0Impl ∧
        MvPolynomial.eval (toCInProof (g m x)) (mvPolynomialInProof_290 j (subalgebraInProof_8 j m)) = 0
  have hcov : ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ J0Impl → MvPolynomial.eval (toCInProof (g m x)) (mvPolynomialInProof_290 j (subalgebraInProof_8 j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, hEmb_5, hF⟩ := argInProof_15 (X D.n 0) T hT.1 S (Option (ContinuousDifferentiableCondition D.n)) F containsSpecialLinearLog hcov
  refine ⟨S', hsub, hEmb_5, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨subalgebraInProof_8, δ, hδ, hdegImpl, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ J0Impl
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ J0Impl ∧ ∃ G, MvPolynomialIsHomogeneousCondition_30 e m G) := fun h => h.1 he
        simp only [subalgebraInProof_8, dif_neg hh, map_zero]
      · exact (monicInProof_33 e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (monicInProof_33 j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ J0Impl
    · exfalso
      have hEmptyIdentity_2 : S' = fun _ => (∅ : Finset (X D.n 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [hEmptyIdentity_2] at hEmb_5
      exact containsSpecialLinearGtEmpty T hT.1 hEmb_5
    · refine ⟨δ, (monicInProof_33 j hj).mono fun m hm => ?_⟩
      refine ⟨mvPolynomialInProof_290 j (subalgebraInProof_8 j m), mvPolynomialNeZero_20 j hm.1, ?_, (mvPolynomialLeTotalDegree_8 j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := mvPolynomialSubsetVars j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

end

end UnlikelyIntersections.GL

namespace UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

noncomputable section

open Filter Topology

theorem analyticAtGtMvPolynomial_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (P : MvPolynomial σ ℂ) {φ : E → σ → ℂ} {x : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x) :
    AnalyticAt ℂ (fun v => MvPolynomial.eval (φ v) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hφ i)

def idealMvPolynomial_29 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} (φ : E → σ → ℂ)
    (x0 : E) : Ideal (MvPolynomial σ ℂ) where
  carrier := {F | ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0}
  zero_mem' := Filter.Eventually.of_forall fun v => by simp
  add_mem' := by
    intro F G hF hG
    filter_upwards [hF, hG] with v h1 h2
    simp [h1, h2]
  smul_mem' := by
    intro c F hF
    filter_upwards [hF] with v h1
    simp [h1]

theorem mvPolynomialIff_12 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    {φ : E → σ → ℂ} {x0 : E} {F : MvPolynomial σ ℂ} :
    F ∈ idealMvPolynomial_29 φ x0 ↔ ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0 := Iff.rfl

theorem isPrimeInProof_6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} [Finite σ]
    {φ : E → σ → ℂ} {x0 : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x0) :
    (idealMvPolynomial_29 φ x0).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    rw [mvPolynomialIff_12] at h
    obtain ⟨v, hvImpl⟩ := h.exists
    simp at hvImpl
  · intro F G hFG
    rw [mvPolynomialIff_12] at hFG ⊢
    rw [mvPolynomialIff_12]
    have hA : ∀ᶠ v in 𝓝 x0, ∀ i, AnalyticAt ℂ (fun v => φ v i) v :=
      Filter.eventually_all.2 fun i => (hφ i).eventually_analyticAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and hFG)
    have hNatDegreeLeN_3 : Metric.ball x0 ε ∈ 𝓝 x0 := Metric.ball_mem_nhds x0 hε
    have hAnalyticOnNhdIdentity_2 : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) F) (Metric.ball x0 ε) :=
      fun v hvImpl => analyticAtGtMvPolynomial_2 F (hball v hvImpl).1
    have hAnalyticOnNhdIdentity_7 : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) G) (Metric.ball x0 ε) :=
      fun v hvImpl => analyticAtGtMvPolynomial_2 G (hball v hvImpl).1
    by_cases hF : ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0
    · exact Or.inl hF
    · right
      refine Filter.mem_of_superset hNatDegreeLeN_3 fun v hvImpl => ?_
      by_contra hG
      have hCoeffMemSubring : ∀ᶠ u in 𝓝 v, MvPolynomial.eval (φ u) G ≠ 0 :=
        (hAnalyticOnNhdIdentity_7 v hvImpl).continuousAt.eventually_ne hG
      have hVolumeIdentity : (fun u => MvPolynomial.eval (φ u) F) =ᶠ[𝓝 v] 0 := by
        filter_upwards [hCoeffMemSubring, Metric.isOpen_ball.mem_nhds hvImpl] with u h1 h2
        have h3 := (hball u h2).2
        rw [map_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_right h1
      have hEqImpl := hAnalyticOnNhdIdentity_2.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x0 ε).isPreconnected hvImpl hVolumeIdentity
      exact hF (Filter.mem_of_superset hNatDegreeLeN_3 fun u hu => hEqImpl hu)

theorem hNeMvPolynomial {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    {P Q : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPa : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, a s] P = 0)
    (hQb : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, b s] Q = 0) :
    ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![a s, b s] H = 0 := by
  by_contra hcon
  push Not at hcon
  let φ : ℂ → Fin 3 → ℂ := fun s => ![s, a s, b s]
  have hφ : ∀ i, AnalyticAt ℂ (fun s => φ s i) 0 := by
    intro i
    fin_cases i
    · exact analyticAt_id
    · exact ha
    · exact hb
  let I := idealMvPolynomial_29 φ 0
  have hIp : I.IsPrime := isPrimeInProof_6 hφ
  let A := MvPolynomial (Fin 3) ℂ ⧸ I
  let mk : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
  have hmkImpl : ∀ F, mk F = 0 ↔ F ∈ I := fun F => Ideal.Quotient.eq_zero_iff_mem
  have hMvPolynomialIdentity_76 : ∀ F, MvPolynomial.aeval (fun i => mk (MvPolynomial.X i)) F = mk F := fun F =>
    (congrArg (fun ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A => ψ F) (MvPolynomial.aeval_unique mk)).symm
  have hAevalIdentity_4 : ∀ (f : Fin 2 → Fin 3) (H : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.aeval (fun i => mk (MvPolynomial.X (f i))) H = mk (MvPolynomial.rename f H) := by
    intro f H
    rw [← hMvPolynomialIdentity_76, MvPolynomial.aeval_rename]
    rfl
  let hValueNonneg_29 : A := mk (MvPolynomial.X 0)
  let α : A := mk (MvPolynomial.X 1)
  let β : A := mk (MvPolynomial.X 2)
  let M := AlgebraicIndependent.matroid ℂ A
  have htrImpl : Transcendental ℂ hValueNonneg_29 := by
    rintro ⟨p, hp, hp0⟩
    apply hp
    have h1 : Polynomial.aeval hValueNonneg_29 p = mk (Polynomial.aeval (MvPolynomial.X 0) p) :=
      Polynomial.aeval_algHom_apply mk (MvPolynomial.X 0) p
    rw [h1, hmkImpl, mvPolynomialIff_12] at hp0
    have h2 : ∀ s, MvPolynomial.eval (φ s) (Polynomial.aeval (MvPolynomial.X 0) p) = p.eval s := by
      intro s
      have h3 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℂ) (φ s)) (MvPolynomial.X 0) p
      rw [MvPolynomial.aeval_X] at h3
      show (MvPolynomial.aeval (R := ℂ) (φ s)) _ = _
      rw [← h3, Polynomial.coe_aeval_eq_eval]
      rfl
    have hpa : AnalyticOnNhd ℂ (fun s => p.eval s) Set.univ := fun s _ =>
      (Polynomial.differentiable p).analyticAt s
    have hz := hpa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) (hp0.mono fun s hs => by
        show Polynomial.eval s p = 0
        rw [← h2 s]
        exact hs)
    exact Polynomial.funext fun r => by simpa using hz (Set.mem_univ r)
  have hIndepEqBy : M.Indep {hValueNonneg_29} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_unique_type_iff).2 htrImpl
  have hclImpl : ∀ (c : A) (j : Fin 3) (R : MvPolynomial (Fin 2) ℂ), c = mk (MvPolynomial.X j) → R ≠ 0 →
      (∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, φ s j] R = 0) → c ∈ M.closure {hValueNonneg_29} := by
    intro c j R hc hR hEvalGt
    by_cases hcs : c = hValueNonneg_29
    · rw [hcs]
      exact M.subset_closure {hValueNonneg_29} (Set.subset_univ _) (Set.mem_singleton _)
    have hnot : ¬ AlgebraicIndepOn ℂ id (insert c {hValueNonneg_29}) := by
      intro hinImpl
      let gg : Fin 2 → (insert c {hValueNonneg_29} : Set A) := ![⟨hValueNonneg_29, by simp⟩, ⟨c, by simp⟩]
      have hgg : Function.Injective gg := by
        intro i1Impl i2Impl h
        fin_cases i1Impl <;> fin_cases i2Impl
        · rfl
        · exact absurd (congrArg Subtype.val h).symm hcs
        · exact absurd (congrArg Subtype.val h) hcs
        · rfl
      have h2 := hinImpl.comp gg hgg
      have h3 : MvPolynomial.aeval ((fun x : (insert c {hValueNonneg_29} : Set A) => id (x : A)) ∘ gg) R = 0 := by
        have e : ((fun x : (insert c {hValueNonneg_29} : Set A) => id (x : A)) ∘ gg) =
            fun i => mk (MvPolynomial.X (![0, j] i)) := by
          funext i
          fin_cases i
          · rfl
          · exact hc
        rw [e, hAevalIdentity_4, hmkImpl, mvPolynomialIff_12]
        refine hEvalGt.mono fun s hs => ?_
        rw [MvPolynomial.eval_rename]
        have e2 : φ s ∘ ![0, j] = ![s, φ s j] := by
          funext i
          fin_cases i <;> rfl
        rw [e2]
        exact hs
      exact hR ((algebraicIndependent_iff.1 h2) R h3)
    rw [AlgebraicIndepOn.insert_iff (by simpa using hcs)] at hnot
    have halImpl : IsAlgebraic (Algebra.adjoin ℂ (id '' {hValueNonneg_29})) c := by
      by_contra h
      exact hnot ⟨hIndepEqBy, h⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    rw [Set.image_id] at halImpl
    exact halImpl
  have hα := hclImpl α 1 P rfl hP (hPa.mono fun s hs => hs)
  have hβ := hclImpl β 2 Q rfl hQ (hQb.mono fun s hs => hs)
  have hfam : AlgebraicIndependent ℂ ![α, β] := by
    rw [algebraicIndependent_iff]
    intro H hH
    have e : ![α, β] = fun i => mk (MvPolynomial.X (![1, 2] i)) := by
      funext i
      fin_cases i <;> rfl
    rw [e, hAevalIdentity_4, hmkImpl, mvPolynomialIff_12] at hH
    by_contra hH0
    exact hcon H hH0 (hH.mono fun s hs => by
      rw [MvPolynomial.eval_rename] at hs
      have e2 : φ s ∘ ![1, 2] = ![a s, b s] := by
        funext i
        fin_cases i <;> rfl
      rw [e2] at hs
      exact fun h => h hs)
  have hNeInProof : α ≠ β := fun h => by
    have := hfam.injective (a₁ := 0) (a₂ := 1) (by simpa using h)
    exact absurd this (by decide)
  have hrange : Set.range ![α, β] = {α, β} := by
    ext c
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]
  have hAlgebraicIndependentEqBy_2 : M.Indep {α, β} := by
    rw [← hrange, AlgebraicIndependent.matroid_indep_iff]
    exact hfam.to_subtype_range
  have h1 : M.eRk {α, β} = 2 := by rw [hAlgebraicIndependentEqBy_2.eRk_eq_encard, Set.encard_pair hNeInProof]
  have h2 : M.eRk {α, β} ≤ 1 := by
    calc M.eRk {α, β} ≤ M.eRk (M.closure {hValueNonneg_29}) :=
          M.eRk_mono (Set.pair_subset hα hβ)
      _ = M.eRk {hValueNonneg_29} := M.eRk_closure_eq _
      _ ≤ ({hValueNonneg_29} : Set A).encard := M.eRk_le_encard _
      _ = 1 := Set.encard_singleton _
  rw [h1] at h2
  exact absurd h2 (by decide)

end

end UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

namespace UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.GL

theorem analyticAtGt_14 {W E F : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : W → E} {w : W} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem analyticAtGt_23 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {PrimrecPredEncCondition ℓ : ℕ} (j : Fin PrimrecPredEncCondition)
    {u : W → X PrimrecPredEncCondition ℓ} {w : W} (hu : AnalyticAt ℂ u w) : AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := analyticAtGt_14 ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin PrimrecPredEncCondition → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this

variable {D : CardSubMembershipCondition} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S : SequenceOfBlowups_2 D.n 0} {g : ZetaCarrier_2 D.n}
  {Λ : Submodule ℚ (Fin D.n → ℚ)} {Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ} {frameInProof : ModelEmbZetaZetaData D}

theorem analyticAtGtFrame {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : frameInProof.Spec T N S g Λ Pm)
    (m : ℕ) {u : W → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : ContinuousDifferentiableCondition D.n) :
    AnalyticAt ℂ (fun s => embInProof_2 (frameInProof.galInProof_2 m (u s)) e) w := by
  have eeImpl : (fun s => embInProof_2 (frameInProof.galInProof_2 m (u s)) e) =
      fun s => (frameInProof.g0Impl m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (frameInProof.eg e) :=
    funext fun s => hF.hFrameIdentity m _ e
  rw [eeImpl]
  exact analyticAt_const.add (analyticAt_const.mul (analyticAtGt_23 _ hu))

theorem mvPolynomialIdentity_158 {σ τ B : Type} [CommRing B] [Algebra ℂ B] (ψ : σ → MvPolynomial τ ℂ)
    (z : τ → B) (P : MvPolynomial σ ℂ) :
    MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P := by
  have h := congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] B => φ P)
    (MvPolynomial.comp_aeval (R := ℂ) (f := ψ) (MvPolynomial.aeval z))
  exact h

theorem mvPolynomialIdentity_125 {σ τ : Type} (ψ : σ → MvPolynomial τ ℂ) (z : τ → ℂ)
    (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (ψ i)) P := by
  show MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
    MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P
  exact mvPolynomialIdentity_158 ψ z P

theorem fEqZero_12 {n k : ℕ} {T' : ℝ} (hT' : T' ≠ 0) {finiteIndexInProof_26 : Fin k → ContinuousDifferentiableCondition n}
    (hinj : Function.Injective finiteIndexInProof_26) (EvalEvalCondition base : ContinuousDifferentiableCondition n → ℂ) {finiteIndexInProof_53 : (Fin k → ℂ) → ContinuousDifferentiableCondition n → ℂ}
    (hJImpl : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), ∀ i,
      finiteIndexInProof_53 v (finiteIndexInProof_26 i) = EvalEvalCondition (finiteIndexInProof_26 i) + ((T' : ℝ) : ℂ) * (base (finiteIndexInProof_26 i) + v i))
    {F : MvPolynomial (ContinuousDifferentiableCondition n) ℂ} (hVarsSubsetUniv : F.vars ⊆ Finset.univ.image finiteIndexInProof_26)
    (hF : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), MvPolynomial.eval (finiteIndexInProof_53 v) F = 0) : F = 0 := by
  classical
  let w : (Fin k → ℂ) → ContinuousDifferentiableCondition n → ℂ := fun v e =>
    if h : ∃ i, finiteIndexInProof_26 i = e then EvalEvalCondition e + ((T' : ℝ) : ℂ) * (base e + v h.choose) else 0
  have hw : ∀ v i, w v (finiteIndexInProof_26 i) = EvalEvalCondition (finiteIndexInProof_26 i) + ((T' : ℝ) : ℂ) * (base (finiteIndexInProof_26 i) + v i) := by
    intro v i
    have h : ∃ i', finiteIndexInProof_26 i' = finiteIndexInProof_26 i := ⟨i, rfl⟩
    simp only [w, dif_pos h]
    rw [hinj h.choose_spec]
  have hagreeImpl : ∀ (a b : ContinuousDifferentiableCondition n → ℂ), (∀ i, a (finiteIndexInProof_26 i) = b (finiteIndexInProof_26 i)) →
      MvPolynomial.eval a F = MvPolynomial.eval b F := by
    intro a b hab
    apply mvPolynomialIdentity_131
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hVarsSubsetUniv he)
    exact hab i
  have han : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (w v) F) Set.univ := by
    intro v _
    apply analyticAtGtMvPolynomial_2
    intro e
    by_cases h : ∃ i, finiteIndexInProof_26 i = e
    · simp only [w, dif_pos h]
      have hp : AnalyticAt ℂ (fun v : Fin k → ℂ => v h.choose) v :=
        (ContinuousLinearMap.proj h.choose : (Fin k → ℂ) →L[ℂ] ℂ).analyticAt v
      exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add hp))
    · simp only [w, dif_neg h]
      exact analyticAt_const
  have logHeightLeFinrank : (fun v => MvPolynomial.eval (w v) F) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hJImpl, hF] with v h1 h2
    rw [Pi.zero_apply, ← h2]
    exact hagreeImpl _ _ fun i => by rw [hw, h1]
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) logHeightLeFinrank
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  have hIsClosedEqPreimage : ((T' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT'
  let va : Fin k → ℂ := fun i => (a (finiteIndexInProof_26 i) - EvalEvalCondition (finiteIndexInProof_26 i)) / ((T' : ℝ) : ℂ) - base (finiteIndexInProof_26 i)
  have hva : ∀ i, a (finiteIndexInProof_26 i) = w va (finiteIndexInProof_26 i) := by
    intro i
    rw [hw]
    have hq := mul_div_cancel₀ (a (finiteIndexInProof_26 i) - EvalEvalCondition (finiteIndexInProof_26 i)) hIsClosedEqPreimage
    simp only [va]
    linear_combination (-1 : ℂ) * hq
  rw [hagreeImpl a (w va) hva]
  exact hz (Set.mem_univ va)

theorem pNeMvPolynomial (hF : frameInProof.Spec T N S g Λ Pm) (m : ℕ) (x : X D.n 0) (hx : x ∈ S m) (k : ℕ)
    (finiteIndexInProof_26 : Fin k → ContinuousDifferentiableCondition D.n) (hinj : Function.Injective finiteIndexInProof_26) (y : ℂ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ)
    (v : Fin k → ℂ)
    (complexInProof_25 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, frameInProof.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (frameInProof.eg (finiteIndexInProof_26 i)) = (frameInProof.emb m x).1 (frameInProof.eg (finiteIndexInProof_26 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image finiteIndexInProof_26 → (Pm j m).vars ⊆ insert j (Finset.univ.image finiteIndexInProof_26) ∧
      MvPolynomial.eval (toCInProof (g m x)) (mvPolynomialInProof_290 j (Pm j m)) ≠ 0)
    (e : ContinuousDifferentiableCondition D.n) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, embInProof_2 (frameInProof.galInProof_2 m (y s)) e] P = 0 := by
  classical
  set J0Impl := Finset.univ.image finiteIndexInProof_26 with hJ0Impl
  set c := embInProof_2 (frameInProof.galInProof_2 m (frameInProof.emb m x)) with hc
  have hcx : c = toCInProof (g m x) := by rw [hc, hF.hFrameEqToC m x hx]; rfl
  let β : ContinuousDifferentiableCondition D.n → ℂ := fun e' =>
    if h : ∃ i, finiteIndexInProof_26 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (finiteIndexInProof_26 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', finiteIndexInProof_26 i' = finiteIndexInProof_26 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have hJImpl : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ J0Impl, embInProof_2 (frameInProof.galInProof_2 m (y s)) e' = c e' + β e' * s := by
    filter_upwards [complexInProof_25] with s hs
    intro e' heImpl
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 heImpl
    rw [hc, hF.hFrameIdentity, hF.hFrameIdentity, hs.2 i, hβ]
    ring
  by_cases he : e ∈ J0Impl
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [hJImpl] with s hs
      simp [hs e he]
  · obtain ⟨hVarsSubsetUniv, hlc⟩ := hLc e he
    let ψ : ContinuousDifferentiableCondition D.n → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [mvPolynomialIdentity_158, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← mvPolynomialIdentity_160, h1, Polynomial.coeff_zero]
    · filter_upwards [complexInProof_25, hJImpl] with s hs hJs
      rw [mvPolynomialIdentity_125]
      obtain ⟨i0, hi0Impl⟩ := hF.hFrameEqMvPolynomial e
      rw [← hs.1 i0, hi0Impl]
      apply mvPolynomialIdentity_131
      intro e' heImpl
      rcases Finset.mem_insert.1 (hVarsSubsetUniv heImpl) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem frameIdentity_5 (hF : frameInProof.Spec T N S g Λ Pm) (m : ℕ) (x : X D.n 0) (hx : x ∈ S m) (k : ℕ)
    (finiteIndexInProof_26 : Fin k → ContinuousDifferentiableCondition D.n) (hinj : Function.Injective finiteIndexInProof_26) (Θ : (Fin k → ℂ) → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (hFrameIdentity_4 : Θ 0 = frameInProof.emb m x)
    (finiteIndexInProof_35 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, frameInProof.f i m (Θ v) = 0) ∧
      frameInProof.h m (Θ v) = frameInProof.h m (frameInProof.emb m x) ∧
      ∀ i, (Θ v).1 (frameInProof.eg (finiteIndexInProof_26 i)) = (frameInProof.emb m x).1 (frameInProof.eg (finiteIndexInProof_26 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image finiteIndexInProof_26 → (Pm j m).vars ⊆ insert j (Finset.univ.image finiteIndexInProof_26) ∧
      MvPolynomial.eval (toCInProof (g m x)) (mvPolynomialInProof_290 j (Pm j m)) ≠ 0)
    (finiteIndexInProof_39 : ∃ (naturalInProof_46 : Fin D.n → ℂ) (laurentSeries : X frameInProof.PrimrecPredEncCondition frameInProof.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
      ∀ x, frameInProof.zeta m x = naturalInProof_46 + laurentSeries x)
    (hFrameIdentity_8 : ∀ y : ℂ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ, AnalyticAt ℂ y 0 → y 0 = frameInProof.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, frameInProof.f i m (y s) = 0) ∧ frameInProof.h m (y s) = frameInProof.h m (frameInProof.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), frameInProof.zeta m (y s) = x.1) →
      (∀ e e' : ContinuousDifferentiableCondition D.n, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![embInProof_2 (frameInProof.galInProof_2 m (y s)) e, embInProof_2 (frameInProof.galInProof_2 m (y s)) e'] H = 0) →
      MetricBallCondition D.subgroupInProof_8 D.a D.subgroupEquiv_3 x.1)
    (hnA : ¬ MetricBallCondition D.subgroupInProof_8 D.a D.subgroupEquiv_3 x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), frameInProof.zeta m (Θ v) = x.1 := by
  obtain ⟨naturalInProof_46, laurentSeries, hζ⟩ := finiteIndexInProof_39
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and finiteIndexInProof_35)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), frameInProof.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, hvImpl, hzvImpl⟩ := hex
  let y : ℂ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs hvImpl ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = frameInProof.emb m x := by simp [y, hFrameIdentity_4]
  have hlinImpl : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have complexInProof_25 := hlinImpl.eventually finiteIndexInProof_35
  have hMetricIdentity_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine hFrameIdentity_8 y (hyA 0 hMetricIdentity_2) hy0 (complexInProof_25.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro hzcImpl
    have hzAImpl : AnalyticOnNhd ℂ (fun s => frameInProof.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => frameInProof.zeta m (y s)) = fun s => naturalInProof_46 + laurentSeries (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (analyticAtGt_14 laurentSeries (hyA s hs))
    have hEqImpl := hzAImpl.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected hMetricIdentity_2 hzcImpl
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply hzvImpl
    have := hEqImpl h1
    simpa [y] using this
  · intro e e'
    have hFrameIdentity_10 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, frameInProof.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (frameInProof.eg (finiteIndexInProof_26 i)) = (frameInProof.emb m x).1 (frameInProof.eg (finiteIndexInProof_26 i)) + s * v i := by
      filter_upwards [complexInProof_25] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := pNeMvPolynomial hF m x hx k finiteIndexInProof_26 hinj y v hFrameIdentity_10 hLc e
    obtain ⟨Q, hQ, hQe⟩ := pNeMvPolynomial hF m x hx k finiteIndexInProof_26 hinj y v hFrameIdentity_10 hLc e'
    exact hNeMvPolynomial (analyticAtGtFrame hF m (hyA 0 hMetricIdentity_2) e) (analyticAtGtFrame hF m (hyA 0 hMetricIdentity_2) e') hP hQ hPe hQe

end

end UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

namespace UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.GL

def algebraMapInProof_7 (D : CardSubMembershipCondition) (z : Fin D.n → ℂ) (i : Fin D.n) : MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ :=
  MvPolynomial.X (i, 0, 0) * MvPolynomial.C (z (D.a i)) + MvPolynomial.X (i, 0, 1) -
    MvPolynomial.C (z i) * (MvPolynomial.X (i, 1, 0) * MvPolynomial.C (z (D.a i)) +
      MvPolynomial.X (i, 1, 1))

variable {D : CardSubMembershipCondition} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S : SequenceOfBlowups_2 D.n 0} {g : ZetaCarrier_2 D.n}
  {Λ : Submodule ℚ (Fin D.n → ℚ)} {Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ} {frameInProof : ModelEmbZetaZetaData D}

theorem fEqFrame (hF : frameInProof.Spec T N S g Λ Pm) (m : ℕ) (x : X D.n 0) (hx : x ∈ S m) (k : ℕ)
    (finiteIndexInProof_26 : Fin k → ContinuousDifferentiableCondition D.n) (hinj : Function.Injective finiteIndexInProof_26) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (hFrameIdentity_4 : Θ 0 = frameInProof.emb m x)
    (finiteIndexInProof_35 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, frameInProof.f i m (Θ v) = 0) ∧
      frameInProof.h m (Θ v) = frameInProof.h m (frameInProof.emb m x) ∧
      ∀ i, (Θ v).1 (frameInProof.eg (finiteIndexInProof_26 i)) = (frameInProof.emb m x).1 (frameInProof.eg (finiteIndexInProof_26 i)) + v i)
    (hzcImpl : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), frameInProof.zeta m (Θ v) = x.1)
    (xEmb : ∀ᶠ x'' in 𝓝 (frameInProof.emb m x), (∀ i, frameInProof.f i m x'' = 0) →
      frameInProof.h m x'' = frameInProof.h m (frameInProof.emb m x) → SubgroupDetCondition_2 D (frameInProof.galInProof_2 m x'') (frameInProof.zeta m x'')) :
    (idealMvPolynomial_29 (fun v => embInProof_2 (frameInProof.galInProof_2 m (Θ v))) 0).IsPrime ∧
    (∀ e, Pm e m ∈ idealMvPolynomial_29 (fun v => embInProof_2 (frameInProof.galInProof_2 m (Θ v))) 0) ∧
    (∀ F : MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ, F.vars ⊆ Finset.univ.image finiteIndexInProof_26 →
      F ∈ idealMvPolynomial_29 (fun v => embInProof_2 (frameInProof.galInProof_2 m (Θ v))) 0 → F = 0) ∧
    (∀ i, algebraMapInProof_7 D x.1 i ∈ idealMvPolynomial_29 (fun v => embInProof_2 (frameInProof.galInProof_2 m (Θ v))) 0) ∧
    (∀ F ∈ idealMvPolynomial_29 (fun v => embInProof_2 (frameInProof.galInProof_2 m (Θ v))) 0,
      MvPolynomial.eval (toCInProof (g m x)) F = 0) := by
  refine ⟨isPrimeInProof_6 fun e => analyticAtGtFrame hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, hi0Impl⟩ := hF.hFrameEqMvPolynomial e
    rw [mvPolynomialIff_12]
    filter_upwards [finiteIndexInProof_35] with v hvImpl
    show MvPolynomial.eval (embInProof_2 (frameInProof.galInProof_2 m (Θ v))) (Pm e m) = 0
    rw [← hi0Impl]
    exact hvImpl.1 i0
  · intro F hVolumeIdentity monicInProof_34
    refine fEqZero_12 hTm hinj (fun e => (frameInProof.g0Impl m e : ℂ)) (fun e => (frameInProof.emb m x).1 (frameInProof.eg e))
      ?_ hVolumeIdentity monicInProof_34
    filter_upwards [finiteIndexInProof_35] with v hvImpl
    intro i
    show embInProof_2 (frameInProof.galInProof_2 m (Θ v)) (finiteIndexInProof_26 i) = (frameInProof.g0Impl m (finiteIndexInProof_26 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((frameInProof.emb m x).1 (frameInProof.eg (finiteIndexInProof_26 i)) + v i)
    rw [hF.hFrameIdentity, hvImpl.2.2 i]
  · intro i
    rw [mvPolynomialIff_12]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (frameInProof.emb m x)) := by
      rw [← hFrameIdentity_4]
      exact hΘ.continuousAt.tendsto
    filter_upwards [finiteIndexInProof_35, hzcImpl, ht.eventually xEmb] with v hvImpl hz hA
    have hM := ((hA hvImpl.1 hvImpl.2.1).2 i).2.2.1
    rw [hz] at hM
    show MvPolynomial.eval (embInProof_2 (frameInProof.galInProof_2 m (Θ v))) (algebraMapInProof_7 D x.1 i) = 0
    simp only [algebraMapInProof_7, map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, embInProof_2]
    linear_combination hM
  · intro F monicInProof_34
    have h0 : MvPolynomial.eval (embInProof_2 (frameInProof.galInProof_2 m (Θ 0))) F = 0 := (mvPolynomialIff_12.1 monicInProof_34).self_of_nhds
    rw [hFrameIdentity_4, hF.hFrameEqToC m x hx] at h0
    exact h0

end

end UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

namespace UnlikelyIntersections.GL

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.GL.SumUpdateAddSupportUpdateZeroTheory_2

theorem frameHS_4 : UnlikelyIntersections.GL.SubgroupModelCondition_2 := by
  intro mvPolynomialInProof_45 subgroupInProof_13 argInProof_15 D T N S g Λ Pm frameInProof k finiteIndexInProof_26 δ hk hinj hT squarefreeCondition_2 hF hLc hδ hdegImpl S' hS' containsSpecialLinearLog hEx
  classical
  set J0Impl := Finset.univ.image finiteIndexInProof_26 with hJ0Impl
  have hVarsSubsetInsert : ∀ᶠ m in filterInProof_5, ∀ j : ContinuousDifferentiableCondition D.n, j ∉ J0Impl → ((Pm j m).vars ⊆ insert j J0Impl ∧
      ∀ x ∈ S m, MvPolynomial.eval (toCInProof (g m x)) (mvPolynomialInProof_290 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ J0Impl
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.filterFrame
  have hz' : ∀ᶠ m in filterInProof_5, ∃ (naturalInProof_46 : Fin D.n → ℂ) (laurentSeries : X frameInProof.PrimrecPredEncCondition frameInProof.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
      ∀ x, frameInProof.zeta m x = naturalInProof_46 + laurentSeries x :=
    hz.mono fun m hm => by
      obtain ⟨naturalInProof_46, laurentSeries, h1, -⟩ := hm
      exact ⟨naturalInProof_46, laurentSeries, h1⟩
  let frameInProof_99 : ℕ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ → (Fin k → ℂ) → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ := fun m x' =>
    if h : AnalyticAtCondition_5 frameInProof.f frameInProof.h (frameInProof.eg ∘ finiteIndexInProof_26) m x' then h.choose else fun _ => x'
  let pc : ℕ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ → Ideal (MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ) := fun m x' =>
    idealMvPolynomial_29 (fun v => embInProof_2 (frameInProof.galInProof_2 m (frameInProof_99 m x' v))) 0
  have hFrameEqMemFilter : ArgCondition_2 (frameInProof.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have hptImpl : ∀ᶠ m in filterInProof_5, ∀ x ∈ frameInProof.pull S S' m,
      (pc m (frameInProof.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (frameInProof.emb m x)) ∧
      (∀ F : MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ, F.vars ⊆ J0Impl → F ∈ pc m (frameInProof.emb m x) → F = 0) ∧
      (∀ i, algebraMapInProof_7 D x.1 i ∈ pc m (frameInProof.emb m x)) ∧
      (∀ F ∈ pc m (frameInProof.emb m x), MvPolynomial.eval (toCInProof (g m x)) F = 0) := by
    filter_upwards [subgroupInProof_13 D T N S g Λ Pm frameInProof hF, squarefreeCondition_2, hVarsSubsetInsert, hEx, hF.encode, hz'] with m h1 h2 h3 h4 h5 h6Impl
    intro x hx
    obtain ⟨hxS, hAevalIdentity_35⟩ := Finset.mem_filter.1 hx
    have fullCondition : AnalyticAtCondition_5 frameInProof.f frameInProof.h (frameInProof.eg ∘ finiteIndexInProof_26) m (frameInProof.emb m x) := h4 _ hAevalIdentity_35
    have hΘ : frameInProof_99 m (frameInProof.emb m x) = fullCondition.choose := by simp only [frameInProof_99, dif_pos fullCondition]
    have hs := fullCondition.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, hA0Impl, hEvalIdentity_10⟩ := hs
    have hFrameIdentity_7 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, frameInProof.f i m (frameInProof_99 m (frameInProof.emb m x) v) = 0) ∧
        frameInProof.h m (frameInProof_99 m (frameInProof.emb m x) v) = frameInProof.h m (frameInProof.emb m x) ∧
        ∀ i, (frameInProof_99 m (frameInProof.emb m x) v).1 (frameInProof.eg (finiteIndexInProof_26 i)) = (frameInProof.emb m x).1 (frameInProof.eg (finiteIndexInProof_26 i)) + v i :=
      hEvalIdentity_10.mono fun v hvImpl => ⟨hvImpl.1, hvImpl.2.1, fun i => by
        have := congrFun hvImpl.2.2 i
        simpa using this⟩
    have hVarsSubsetInsert_2 : ∀ j, j ∉ J0Impl → (Pm j m).vars ⊆ insert j J0Impl ∧
        MvPolynomial.eval (toCInProof (g m x)) (mvPolynomialInProof_290 j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have hzcImpl := frameIdentity_5 hF m x hxS k finiteIndexInProof_26 hinj (frameInProof_99 m (frameInProof.emb m x)) hA hA0Impl hFrameIdentity_7 hVarsSubsetInsert_2 h6Impl
      (h1 x hxS) (h2 x hxS).2
    have hx' : frameInProof.emb m x ∈ frameInProof.toRingHomInProof S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact fEqFrame hF m x hxS k finiteIndexInProof_26 hinj hTm (frameInProof_99 m (frameInProof.emb m x)) hA hA0Impl hFrameIdentity_7 hzcImpl (h5 _ hx')
  have hne' : ∀ᶠ m in filterInProof_5, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := containsSpecialLinearLog
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ)) := fun m =>
    (frameInProof.pull S S' m).image fun x => pc m (frameInProof.emb m x)
  have hcard : ∀ᶠ m in filterInProof_5, (Ps m).card ≤ δ ^ (4 * D.n) := by
    filter_upwards [hptImpl, hVarsSubsetInsert, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have hInlIdentity_13 := hS' m hx'
    unfold ModelEmbZetaZetaData.toRingHomInProof at hInlIdentity_13
    obtain ⟨x0, hMemImage, -⟩ := Finset.mem_image.1 hInlIdentity_13
    refine mvPolynomialInProof_45 D.n J0Impl δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, hdegImpl j m⟩
      intro h0
      have h0Impl : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 hMemImage
      rw [h0Impl]
      simp [mvPolynomialInProof_290]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F hVolumeIdentity monicInProof_34 => hp3 F hVolumeIdentity monicInProof_34⟩
  set K := δ ^ (4 * D.n) with hK
  let col : ℕ → X D.n 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (frameInProof.emb m x))) K
  let subalgebraValuationSubring : Fin (K + 1) → ArgCarrier (X D.n 0) := fun i m =>
    (frameInProof.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in filterInProof_5, ∀ x ∈ frameInProof.pull S S' m, ∃ i, x ∈ subalgebraValuationSubring i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have hContainsSpecialLinearEqBy : ContainsSpecialLinearImpl T (frameInProof.pull S S') := by
    obtain ⟨η, hη, hc⟩ := containsSpecialLinearLog
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (frameInProof.pull S S' m).image (frameInProof.emb m) := by
      intro x' hx'
      have hInlIdentity_13 := hS' m hx'
      unfold ModelEmbZetaZetaData.toRingHomInProof at hInlIdentity_13
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hInlIdentity_13
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, hSInProof_3, hFi⟩ :=
    argInProof_15 (X D.n 0) T hT.1 (frameInProof.pull S S') (Fin (K + 1)) subalgebraValuationSubring hContainsSpecialLinearEqBy hcov
  have hSEqBy : ∀ᶠ m in filterInProof_5, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := hSInProof_3
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X D.n 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, hSInProof_3, ?_, ?_⟩
  · filter_upwards [hptImpl, squarefreeCondition_2, hcard, hSEqBy] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have hp0P := hsub m hp0
    have hxS := hFrameEqMemFilter m hxP
    have hEmb := hFrameEqMemFilter m hp0P
    have hmxImpl : pc m (frameInProof.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (frameInProof.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hp0P)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ hmxImpl), min_eq_left (hlt _ hm0)] at c1 c2
    have hValuationIff : pc m (frameInProof.emb m x) = pc m (frameInProof.emb m (p0 m)) :=
      (List.idxOf_inj hmxImpl).1 (c1.trans c2.symm)
    obtain ⟨hValuationConditionIdentity, -⟩ := hR _ hEmb
    obtain ⟨hEmb_7, hEmb_6⟩ := hR x hxS
    refine ⟨?_, hEmb_6⟩
    obtain ⟨hb, hdetImpl, hZImpl⟩ := hValuationConditionIdentity
    obtain ⟨hEmb_8, hEmb_10⟩ := hEmb_7.2.2
    refine ⟨hb, hdetImpl, hEmb_8, fun i' => ?_⟩
    obtain ⟨r1, r2, addBound, -, -, hideal⟩ := hEmb_10 i'
    obtain ⟨-, -, -, q4Impl, -, q6⟩ := hZImpl.2 i'
    refine ⟨r1, r2, addBound, q4Impl, ?_, fun hi => ⟨(hideal hi).1, (q6 hi).2⟩⟩
    have hmem := (hm x hxP).2.2.2.1 i'
    rw [hValuationIff] at hmem
    have hHasStrictDerivAtSmulIdentity := (hm _ hp0P).2.2.2.2 _ hmem
    simp only [algebraMapInProof_7, map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, toCInProof,
      embInProof_2, toC, toR, Matrix.map_apply, Complex.ofReal_intCast] at hHasStrictDerivAtSmulIdentity ⊢
    linear_combination hHasStrictDerivAtSmulIdentity
  · filter_upwards [hSEqBy] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

end

end UnlikelyIntersections.GL
