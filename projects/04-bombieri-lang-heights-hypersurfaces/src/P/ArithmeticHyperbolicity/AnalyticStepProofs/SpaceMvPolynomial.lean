import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic

private lemma contDiffGtEval {M : ℕ} (p : MvPolynomial (Fin M) ℂ) :
    ContDiff ℂ 1 fun v : Space M => MvPolynomial.eval v p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℂ 1 fun _ : Space M => c)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private lemma mvPolynomialIdentity_5 {M e : ℕ} {p : MvPolynomial (Fin M) ℂ} (hp : p.IsHomogeneous e)
    (c : ℂ) (v : Space M) : MvPolynomial.eval (c • v) p = c ^ e * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = e := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdegImpl]
  ring

private lemma normLeDetIdentity {N : ℕ} (v : Space N) : ‖v‖ ^ 2 ≤ detIdentity v := by
  have h0 : 0 ≤ detIdentity v := Finset.sum_nonneg fun i _ => by positivity
  have hle : ‖v‖ ≤ Real.sqrt (detIdentity v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.le_sqrt (norm_nonneg _) h0]
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (detIdentity v) ^ 2 := by gcongr
    _ = detIdentity v := Real.sq_sqrt h0

private lemma detIdentityLeCard_2 {N : ℕ} (v : Space N) : detIdentity v ≤ N * ‖v‖ ^ 2 := by
  unfold detIdentity
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma starEqDetIdentity_4 {N : ℕ} (v : Space N) : star v ⬝ᵥ v = (detIdentity v : ℂ) := by
  unfold detIdentity dotProduct
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.conj_mul']

private lemma valuePos_31 {N : ℕ} {v : Space N} (hvImpl : v ≠ 0) : 0 < detIdentity v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hvImpl
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma normIdentity_11 {N : ℕ} (y V : Space N) (c : ℂ) : measurableEqCons y (c • V) = ‖c‖ ^ 2 * measurableEqCons y V := by
  have h1 : detIdentity (c • V) = ‖c‖ ^ 2 * detIdentity V := by
    unfold detIdentity
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_pow]
  unfold measurableEqCons
  rw [h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma derivIdentity_17 (hG : DepLamAllDepData) {N : ℕ} {X F : ℂ → Space N} {q : ℂ → ℂ}
    (hX : X =ᶠ[𝓝 0] fun z => q z • F z) (hq : DifferentiableAt ℂ q 0) (hq0Impl : q 0 ≠ 0)
    (hF : DifferentiableAt ℂ F 0) (hF0 : F 0 ≠ 0) :
    measurableEqCons (X 0) (deriv X 0) = measurableEqCons (F 0) (deriv F 0) := by
  have h0 : X 0 = q 0 • F 0 := hX.eq_of_nhds
  have hd : deriv X 0 = q 0 • deriv F 0 + deriv q 0 • F 0 := by
    rw [hX.deriv_eq]
    exact (hq.hasDerivAt.smul hF.hasDerivAt).deriv
  rw [h0, hd]
  exact (((hG N 0).2 (F 0) hF0).2 (deriv F 0)).2.2.2 (q 0) (deriv q 0) hq0Impl

private lemma mvPolynomialLeFderiv (hG : DepLamAllDepData) {M N e : ℕ} (b : Fin N → MvPolynomial (Fin M) ℂ)
    (hb : ∀ i, (b i).IsHomogeneous e) {G : ℂ → Space M} (differentiableAtInProof_33 : DifferentiableAt ℂ G 0) (hG0Impl : G 0 ≠ 0)
    (hbG : (fun l => MvPolynomial.eval (G 0) (b l)) ≠ 0) :
    measurableEqCons (fun l => MvPolynomial.eval (G 0) (b l)) (deriv (fun z l => MvPolynomial.eval (G z) (b l)) 0) ≤
      N * ‖fderiv ℂ (fun v : Space M => fun l => MvPolynomial.eval v (b l)) (G 0)‖ ^ 2 * detIdentity (G 0) /
        detIdentity (fun l => MvPolynomial.eval (G 0) (b l)) * measurableEqCons (G 0) (deriv G 0) := by
  set matrixInProof_20 : Space M → Space N := fun v l => MvPolynomial.eval v (b l) with matrixSpace
  set v := G 0 with hvImpl
  set L := fderiv ℂ matrixInProof_20 v with hL
  have hMatrixBound_2 : ContDiff ℂ 1 matrixInProof_20 := contDiff_pi.2 fun l => contDiffGtEval (b l)
  have hDifferentiableIdentity_2 : Differentiable ℂ matrixInProof_20 := hMatrixBound_2.differentiable (by norm_num)
  set κ : ℂ := -(star v ⬝ᵥ deriv G 0) / (detIdentity v : ℂ) with hκ
  set c : ℂ → ℂ := fun z => 1 + κ * z with hc
  set W : Space M := deriv G 0 + κ • v with hW
  have hcd : HasDerivAt c κ 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul κ).const_add 1
    convert h using 1
    · rfl
    · simp
  have evalRingHomInProof_6 : HasDerivAt (fun z => c z • G z) W 0 := by
    have h := hcd.smul differentiableAtInProof_33.hasDerivAt
    have e : c 0 • deriv G 0 + κ • G 0 = W := by simp [hc, hW, hvImpl]
    rw [e] at h
    exact h
  have hFtImpl : HasDerivAt (fun z => matrixInProof_20 (c z • G z)) (L W) 0 := by
    have h1 := (hDifferentiableIdentity_2 v).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℂ)) evalRingHomInProof_6 (by simp [hc, hvImpl])
    exact h1
  have hMatrixIdentity_175 : (fun z => matrixInProof_20 (c z • G z)) = fun z => c z ^ e • matrixInProof_20 (G z) := by
    funext z l
    simp [matrixSpace, mvPolynomialIdentity_5 (hb l)]
  have finiteDimensionalInProof_43 : DifferentiableAt ℂ (fun z => matrixInProof_20 (G z)) 0 := (hDifferentiableIdentity_2 _).comp (0 : ℂ) differentiableAtInProof_33
  have hF0 : matrixInProof_20 (G 0) ≠ 0 := hbG
  have hstep1 : measurableEqCons (matrixInProof_20 (G 0)) (deriv (fun z => matrixInProof_20 (G z)) 0) = measurableEqCons (matrixInProof_20 (G 0)) (L W) := by
    have := derivIdentity_17 hG (X := fun z => matrixInProof_20 (c z • G z)) (F := fun z => matrixInProof_20 (G z))
      (q := fun z => c z ^ e) (Filter.EventuallyEq.of_eq hMatrixIdentity_175) (hcd.differentiableAt.pow e) (by simp [hc]) finiteDimensionalInProof_43 hF0
    rw [← this, hFtImpl.deriv]
    simp [hc]
  have hv0Impl : 0 < detIdentity v := valuePos_31 hG0Impl
  have hDetIdentityEqValuePos : 0 < detIdentity (matrixInProof_20 (G 0)) := valuePos_31 hF0
  have hYIdentity_2 : star v ⬝ᵥ W = 0 := by
    rw [hW, dotProduct_add, dotProduct_smul, starEqDetIdentity_4, hκ, smul_eq_mul]
    have : (detIdentity v : ℂ) ≠ 0 := by exact_mod_cast hv0Impl.ne'
    field_simp
    ring
  have hfW : measurableEqCons v W = detIdentity W / detIdentity v := by
    unfold measurableEqCons
    rw [hYIdentity_2, norm_zero]
    field_simp
    ring
  have hinv : measurableEqCons v W = measurableEqCons v (deriv G 0) := by
    have := (((hG M 0).2 v hG0Impl).2 (deriv G 0)).2.2.2 1 κ one_ne_zero
    simpa [hW] using this
  have hbound : measurableEqCons (matrixInProof_20 (G 0)) (L W) ≤ detIdentity (L W) / detIdentity (matrixInProof_20 (G 0)) :=
    (((hG N 0).2 (matrixInProof_20 (G 0)) hF0).2 (L W)).2.2.1
  have subringMembership_2 : detIdentity (L W) ≤ N * ‖L‖ ^ 2 * detIdentity W := by
    calc detIdentity (L W) ≤ N * ‖L W‖ ^ 2 := detIdentityLeCard_2 _
      _ ≤ N * (‖L‖ ^ 2 * ‖W‖ ^ 2) := by
          gcongr
          rw [← mul_pow]
          gcongr
          exact L.le_opNorm W
      _ ≤ N * (‖L‖ ^ 2 * detIdentity W) := by gcongr; exact normLeDetIdentity W
      _ = N * ‖L‖ ^ 2 * detIdentity W := by ring
  have hnW : detIdentity W = detIdentity v * measurableEqCons v (deriv G 0) := by
    rw [← hinv, hfW]; field_simp
  show measurableEqCons (matrixInProof_20 (G 0)) (deriv (fun z => matrixInProof_20 (G z)) 0) ≤ N * ‖L‖ ^ 2 * detIdentity v / detIdentity (matrixInProof_20 (G 0)) * measurableEqCons v (deriv G 0)
  rw [hstep1]
  calc measurableEqCons (matrixInProof_20 (G 0)) (L W) ≤ detIdentity (L W) / detIdentity (matrixInProof_20 (G 0)) := hbound
    _ ≤ N * ‖L‖ ^ 2 * detIdentity W / detIdentity (matrixInProof_20 (G 0)) := by gcongr
    _ = N * ‖L‖ ^ 2 * detIdentity v / detIdentity (matrixInProof_20 (G 0)) * measurableEqCons v (deriv G 0) := by rw [hnW]; ring

private lemma differentiableOnEqDifferentiableAt {M : ℕ} {S : Set (Space M)} (hS : IsClosedInsertCondition S) {Y : ℂ → Space M}
    (hY : DifferentiableOn ℂ Y (ball 0 1)) (hRangeIffAeval : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ insert 0 S) (hY0Impl : Y 0 ≠ 0) :
    ∃ (G : ℂ → Space M) (p : ℂ → ℂ), DifferentiableOn ℂ G (ball 0 (1 / 2)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) ∧ G 0 = Y 0 ∧ DifferentiableAt ℂ p 0 ∧ p 0 = 1 ∧
        Y =ᶠ[𝓝 0] fun z => p z • G z := by
  set U : Set ℂ := closedBall 0 (1 / 2) with hU
  have hPolynomialIdentity_2 : U ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hLamIdentity : AnalyticOnNhd ℂ Y (ball 0 1) := hY.analyticOnNhd isOpen_ball
  have hBallEqMemBallSelf : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hContinuousAtIdentity_7 : ContinuousAt Y 0 := (hLamIdentity 0 hBallEqMemBallSelf).continuousAt
  have hmBImpl : MeromorphicOn Y (ball 0 1) := hLamIdentity.meromorphicOn
  have hMeromorphicOrderAtNeTop : meromorphicOrderAt Y 0 ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hmBImpl 0 hBallEqMemBallSelf)]
    exact nhdsWithin_le_nhds (hContinuousAtIdentity_7.eventually_ne hY0Impl)
  have hordImpl : ∀ u : U, meromorphicOrderAt Y u ≠ ⊤ := fun u =>
    hmBImpl.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) 1).isPreconnected hBallEqMemBallSelf (hPolynomialIdentity_2 u.2) hMeromorphicOrderAtNeTop
  obtain ⟨g, hga, hgne, hgeqImpl⟩ := (hmBImpl.mono_set hPolynomialIdentity_2).extract_zeros_poles hordImpl
    ((MeromorphicOn.divisor Y U).finiteSupport (isCompact_closedBall 0 (1 / 2)))
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ MeromorphicOn.divisor Y U u
  have hnz : Y ⁻¹' {0}ᶜ ∈ codiscreteWithin U :=
    codiscreteWithin_mono hPolynomialIdentity_2 (hLamIdentity.preimage_zero_mem_codiscreteWithin hY0Impl hBallEqMemBallSelf
      ⟨⟨0, hBallEqMemBallSelf⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩)
  set T : Set ℂ := {z | Y z = (P • g) z} ∩ Y ⁻¹' {0}ᶜ
  have hT : T ∈ codiscreteWithin U := Filter.inter_mem hgeqImpl hnz
  have submoduleMatrix_216 : ∀ z ∈ ball (0 : ℂ) (1 / 2), ∀ᶠ w in 𝓝[≠] z, w ∈ T ∧ w ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have hzUImpl : z ∈ U := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hT) z hzUImpl
    have h2 : U ∈ 𝓝[≠] z := nhdsWithin_le_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    have h3 : ball (0 : ℂ) 1 ∈ 𝓝[≠] z := nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hPolynomialIdentity_2 hzUImpl))
    filter_upwards [h1, h2, h3] with w hw1 hw2Impl hPowIdentity_11
    refine ⟨?_, hPowIdentity_11⟩
    rcases hw1 with hw1 | hw1
    · exact hw1
    · exact absurd hw2Impl hw1
  have hgSImpl : ∀ z ∈ ball (0 : ℂ) (1 / 2), g z ∈ S := by
    intro z hz
    have hzUImpl : z ∈ U := ball_subset_closedBall hz
    have logHeightLeFinrank : ∀ᶠ w in 𝓝[≠] z, g w ∈ insert 0 S := by
      filter_upwards [submoduleMatrix_216 z hz] with w ⟨⟨hw1, hw2Impl⟩, hPowIdentity_11⟩
      have hMulEqAevalIdentity : Y w ≠ 0 := hw2Impl
      have hw1Impl : Y w = P w • g w := hw1
      have hMvPolynomialEqZero_2 : P w ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hw1Impl
        exact hMulEqAevalIdentity hw1Impl
      have hRangeIffAeval : Y w ∈ S := ((hRangeIffAeval w hPowIdentity_11).resolve_left hMulEqAevalIdentity)
      have : g w = (P w)⁻¹ • Y w := by rw [hw1Impl, smul_smul, inv_mul_cancel₀ hMvPolynomialEqZero_2, one_smul]
      rw [this]
      exact Or.inr (hS.2.2 _ hRangeIffAeval _ (inv_ne_zero hMvPolynomialEqZero_2))
    have hmem : g z ∈ insert 0 S :=
      hS.2.1.mem_of_tendsto ((hga z hzUImpl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) logHeightLeFinrank
    exact hmem.resolve_left (hgne ⟨z, hzUImpl⟩)
  have hMetricIdentity_5 : (0 : ℂ) ∈ U := mem_closedBall_self (by norm_num)
  have hMapEqZeroIffIdentity : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hgne ⟨0, hMetricIdentity_5⟩)
  have hContinuousAtIdentity_2 : ContinuousAt g 0 := (hga 0 hMetricIdentity_5).continuousAt
  have hDifferentiableAtIdentity_13 : DifferentiableAt ℂ g 0 := (hga 0 hMetricIdentity_5).differentiableAt
  have hDifferentiableAtIdentity_23 : DifferentiableAt ℂ Y 0 := (hLamIdentity 0 hBallEqMemBallSelf).differentiableAt
  set p₀ : ℂ → ℂ := fun z => Y z i / g z i
  have hgi : ∀ᶠ w in 𝓝 (0 : ℂ), g w i ≠ 0 :=
    ((continuous_apply i).continuousAt.comp hContinuousAtIdentity_2).eventually_ne hi
  have hDifferentiableAtIdentity_4 : DifferentiableAt ℂ p₀ 0 :=
    (differentiableAt_pi.1 hDifferentiableAtIdentity_23 i).div (differentiableAt_pi.1 hDifferentiableAtIdentity_13 i) hi
  have intermediateFieldInProof_132 : Y =ᶠ[𝓝[≠] 0] fun z => p₀ z • g z := by
    filter_upwards [submoduleMatrix_216 0 hMapEqZeroIffIdentity, nhdsWithin_le_nhds hgi] with w ⟨⟨hw1, _⟩, _⟩ hwi
    have hw1Impl : Y w = P w • g w := hw1
    have hcoord : Y w i = P w * g w i := by rw [hw1Impl]; rfl
    have : p₀ w = P w := by simp only [p₀]; rw [hcoord, mul_div_cancel_right₀ _ hwi]
    rw [this, hw1Impl]
  have hN : Y =ᶠ[𝓝 0] fun z => p₀ z • g z :=
    (hContinuousAtIdentity_7.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (hDifferentiableAtIdentity_4.continuousAt.smul hContinuousAtIdentity_2)).1 intermediateFieldInProof_132
  have hEqOfNhdsIdentity : Y 0 = p₀ 0 • g 0 := hN.eq_of_nhds
  have hc : p₀ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hEqOfNhdsIdentity
    exact hY0Impl hEqOfNhdsIdentity
  refine ⟨fun z => p₀ 0 • g z, fun z => p₀ z / p₀ 0, ?_, ?_, hEqOfNhdsIdentity.symm, hDifferentiableAtIdentity_4.div_const _, div_self hc, ?_⟩
  · show DifferentiableOn ℂ (p₀ 0 • g) _
    exact ((hga.differentiableOn).mono ball_subset_closedBall).const_smul _
  · intro z hz
    exact hS.2.2 _ (hgSImpl z hz) _ hc
  · filter_upwards [hN] with w hw
    rw [hw, smul_smul, div_mul_cancel₀ _ hc]

private lemma derivLeMul {M : ℕ} {S : Set (Space M)} {D : ℝ}
    (hD : ∀ X : ℂ → Space M, DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) →
      measurableEqCons (X 0) (deriv X 0) ≤ D)
    {G : ℂ → Space M} (hG : DifferentiableOn ℂ G (ball 0 (1 / 2))) (hBallMembership_3 : ∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) :
    measurableEqCons (G 0) (deriv G 0) ≤ 4 * D := by
  have hmaps : ∀ w ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * w ∈ ball (0 : ℂ) (1 / 2) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul]
    norm_num
    linarith
  have hZImpl : DifferentiableOn ℂ (fun w => G ((1 / 2 : ℂ) * w)) (ball 0 1) :=
    hG.comp (differentiableOn_id.const_mul _) hmaps
  have hG0Impl : DifferentiableAt ℂ G 0 := hG.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have h := hD _ hZImpl fun w hw => hBallMembership_3 _ (hmaps w hw)
  have hd : deriv (fun w => G ((1 / 2 : ℂ) * w)) 0 = (1 / 2 : ℂ) • deriv G 0 := by
    rw [deriv_comp_mul_left]
    simp
  simp only [mul_zero, hd, normIdentity_11] at h
  norm_num at h
  linarith

theorem spaceMvPolynomial : BrodyCondition := by
  intro hG hB N n M e C S a b h hS derivInProof_7 he hb hab y hy hhy
  obtain ⟨subringMvPowerSeries, hDS⟩ := hB M S hS derivInProof_7
  set A : Space N → Space M := fun x i => MvPolynomial.eval x (a i)
  set matrixInProof_20 : Space M → Space N := fun v l => MvPolynomial.eval v (b l)
  have gam_3 : ContDiff ℂ 1 A := contDiff_pi.2 fun i => contDiffGtEval (a i)
  have hBd : ContDiff ℂ 1 matrixInProof_20 := contDiff_pi.2 fun l => contDiffGtEval (b l)
  have hNatDegreeEqPolynomial : ContDiff ℂ 1 fun x : Space N => MvPolynomial.eval x h := contDiffGtEval h
  have hBA : ∀ x ∈ C.pts, matrixInProof_20 (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [matrixInProof_20, A] using (hab x hx).2 l
  have hMatrixNonneg_2 : matrixInProof_20 0 = 0 := funext fun l => by
    have := mvPolynomialIdentity_5 (hb l) 0 0
    simpa [matrixInProof_20, zero_pow he.ne'] using this
  have hContinuousIdentity_4 : ∀ {k : ℕ}, Continuous fun v : Space k => detIdentity v := fun {k} => by
    unfold detIdentity; fun_prop
  set K : Space M → ℝ := fun v => N * ‖fderiv ℂ matrixInProof_20 v‖ ^ 2 * detIdentity v / detIdentity (matrixInProof_20 v)
  have hMatrixNeSmulNeZero : matrixInProof_20 (A y) ≠ 0 := by rw [hBA y hy]; exact smul_ne_zero hhy hy.1
  have hKc : ContinuousAt K (A y) := by
    have h1 : Continuous (fderiv ℂ matrixInProof_20) := hBd.continuous_fderiv one_ne_zero
    refine ContinuousAt.div ?_ (hContinuousIdentity_4.comp hBd.continuous).continuousAt (valuePos_31 hMatrixNeSmulNeZero).ne'
    exact ((continuousAt_const.mul ((continuous_norm.comp h1).pow 2).continuousAt).mul hContinuousIdentity_4.continuousAt)
  have logHeightLeFinrank : ∀ᶠ x in 𝓝 y, K (A x) ≤ K (A y) + 1 ∧ MvPolynomial.eval x h ≠ 0 := by
    have h1 : ∀ᶠ v in 𝓝 (A y), K v < K (A y) + 1 := hKc.eventually (gt_mem_nhds (lt_add_one _))
    exact (gam_3.continuous.continuousAt.eventually h1 |>.mono fun x hx => hx.le).and
      (hNatDegreeEqPolynomial.continuous.continuousAt.eventually_ne hhy)
  have hDetIdentityEqSumNonneg : ∀ {k : ℕ} (v : Space k), 0 ≤ detIdentity v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have hK0 : 0 ≤ K (A y) + 1 := by
    have : 0 ≤ K (A y) := div_nonneg (mul_nonneg (by positivity) (hDetIdentityEqSumNonneg _)) (hDetIdentityEqSumNonneg _)
    linarith
  refine ⟨(K (A y) + 1) * (4 * subringMvPowerSeries), ?_⟩
  filter_upwards [logHeightLeFinrank] with x ⟨hxK, hxh⟩
  intro X hX hClosedBallMembership
  have hPtsEqMemBallSelf : x ∈ C.pts := hClosedBallMembership ▸ hX.2 0 (mem_ball_self one_pos)
  have differentiableOnBall_3 : DifferentiableOn ℂ (fun z => A (X z)) (ball 0 1) :=
    (gam_3.differentiable one_ne_zero).comp_differentiableOn hX.1
  have hRangeIffAeval : ∀ z ∈ ball (0 : ℂ) 1, A (X z) ∈ insert 0 S := fun z hz => (hab (X z) (hX.2 z hz)).1
  have hY0Impl : A (X 0) ≠ 0 := by
    intro h0
    have h1 : matrixInProof_20 (A x) = 0 := by rw [← hClosedBallMembership, h0, hMatrixNonneg_2]
    rw [hBA x hPtsEqMemBallSelf] at h1
    exact smul_ne_zero hxh hPtsEqMemBallSelf.1 h1
  obtain ⟨G, p, differentiableAtInProof_33, hBallMembership_3, hG0Impl, hpd, hp0, hYLeP⟩ := differentiableOnEqDifferentiableAt hS differentiableOnBall_3 hRangeIffAeval hY0Impl
  have hDifferentiableAtIdentity_3 : DifferentiableAt ℂ G 0 := differentiableAtInProof_33.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have hDifferentiableAtIdentity_10 : DifferentiableAt ℂ X 0 := hX.1.differentiableAt (ball_mem_nhds 0 one_pos)
  have encodeInProof_10 : G 0 = A x := by rw [hG0Impl, hClosedBallMembership]
  have hPowerSeriesDistinct_4 : G 0 ≠ 0 := hG0Impl ▸ hY0Impl
  have hF0 : matrixInProof_20 (G 0) = MvPolynomial.eval x h • x := by rw [encodeInProof_10, hBA x hPtsEqMemBallSelf]
  have hMatrixNeSmulNeZero_2 : matrixInProof_20 (G 0) ≠ 0 := hF0 ▸ smul_ne_zero hxh hPtsEqMemBallSelf.1
  have finiteDimensionalInProof_43 : DifferentiableAt ℂ (fun z => matrixInProof_20 (G z)) 0 := (hBd.differentiable one_ne_zero (G 0)).comp 0 hDifferentiableAtIdentity_3
  have hDifferentiableAtIdentity_27 : DifferentiableAt ℂ (fun z => MvPolynomial.eval (X z) h) 0 :=
    (hNatDegreeEqPolynomial.differentiable one_ne_zero (X 0)).comp 0 hDifferentiableAtIdentity_10
  have hMvPolynomialDistinct_18 : MvPolynomial.eval (X 0) h ≠ 0 := hClosedBallMembership ▸ hxh
  have hNatDegreeStrictBound : DifferentiableAt ℂ (fun z => p z ^ e / MvPolynomial.eval (X z) h) 0 := (hpd.pow e).div hDifferentiableAtIdentity_27 hMvPolynomialDistinct_18
  have hq0Impl : p 0 ^ e / MvPolynomial.eval (X 0) h ≠ 0 := by simp [hp0, hMvPolynomialDistinct_18]
  have hMvPolynomialIdentity_19 : X =ᶠ[𝓝 0] fun z => (p z ^ e / MvPolynomial.eval (X z) h) • matrixInProof_20 (G z) := by
    filter_upwards [hYLeP, hDifferentiableAtIdentity_27.continuousAt.eventually_ne hMvPolynomialDistinct_18, ball_mem_nhds (0 : ℂ) one_pos] with z hz houseInProof_9 hzb
    have h1 : matrixInProof_20 (A (X z)) = MvPolynomial.eval (X z) h • X z := hBA (X z) (hX.2 z hzb)
    have h2 : matrixInProof_20 (A (X z)) = p z ^ e • matrixInProof_20 (G z) := by
      rw [hz]; funext l; simp [matrixInProof_20, mvPolynomialIdentity_5 (hb l)]
    rw [h2] at h1
    rw [div_eq_mul_inv, mul_comm, mul_smul, h1, smul_smul, inv_mul_cancel₀ houseInProof_9, one_smul]
  have step1Impl := derivIdentity_17 hG hMvPolynomialIdentity_19 hNatDegreeStrictBound hq0Impl finiteDimensionalInProof_43 hMatrixNeSmulNeZero_2
  have step2Impl := mvPolynomialLeFderiv hG b hb hDifferentiableAtIdentity_3 hPowerSeriesDistinct_4 hMatrixNeSmulNeZero_2
  have step3 := derivLeMul hDS differentiableAtInProof_33 hBallMembership_3
  have hDerivIdentity_2 : 0 ≤ measurableEqCons (G 0) (deriv G 0) := (((hG M 0).2 (G 0) hPowerSeriesDistinct_4).2 (deriv G 0)).2.1
  calc measurableEqCons x (deriv X 0) = measurableEqCons (matrixInProof_20 (G 0)) (deriv (fun z => matrixInProof_20 (G z)) 0) := hClosedBallMembership ▸ step1Impl
    _ ≤ K (G 0) * measurableEqCons (G 0) (deriv G 0) := step2Impl
    _ ≤ (K (A y) + 1) * measurableEqCons (G 0) (deriv G 0) := mul_le_mul_of_nonneg_right (encodeInProof_10 ▸ hxK) hDerivIdentity_2
    _ ≤ (K (A y) + 1) * (4 * subringMvPowerSeries) := mul_le_mul_of_nonneg_left step3 hK0

end Arithmetic.Hyperbolic
