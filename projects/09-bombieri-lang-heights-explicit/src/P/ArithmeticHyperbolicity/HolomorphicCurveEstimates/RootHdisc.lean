import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.IntegralLeNNReal
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ENNRealLeBall2
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.TailGt
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.SpaceGtLog

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic

open LowerSemicontinuousAtCompUpperTheory FunUniqueApplySetLIntegralCompTheory UpperSemicontinuousAtUpperTheory DifferentiableOneSupportFderivTheory

variable {n : ℕ}

private lemma detIdentityNonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma completionIdentityPos (Z : UniformlyEncardCondition n) (a : ℕ) {ξ : Space n} (h : MvPolynomial.eval ξ Z.metricStrictBound ≠ 0) :
    0 < Z.completionIdentity a ξ := by
  have h2 : 0 < 2 + detIdentity ξ := by have := detIdentityNonneg ξ; linarith
  exact pow_pos (div_pos (norm_pos_iff.mpr h) (pow_pos h2 a)) a

private lemma completionIdentityBound_3 (Z : UniformlyEncardCondition n) (a : ℕ) {K : Set (Space n)} (hK : IsCompact K)
    (hd : ∀ ξ ∈ K, MvPolynomial.eval ξ Z.metricStrictBound ≠ 0) : ∃ γ > 0, ∀ ξ ∈ K, γ ≤ Z.completionIdentity a ξ := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · exact ⟨1, one_pos, by simp⟩
  have h2 : Continuous fun ξ : Space n => 2 + detIdentity ξ := by unfold detIdentity; fun_prop
  have hc : ContinuousOn (Z.completionIdentity a) K := by
    refine Continuous.continuousOn ?_
    unfold UniformlyEncardCondition.completionIdentity
    refine Continuous.pow (Continuous.div (MvPolynomial.continuous_eval _).norm (h2.pow a) fun ξ => ?_) a
    exact pow_ne_zero _ (by have := detIdentityNonneg ξ; linarith)
  obtain ⟨x, hx, hminImpl⟩ := hK.exists_isMinOn hNeInProof hc
  exact ⟨Z.completionIdentity a x, completionIdentityPos Z a (hd x hx), fun ξ hξ => hminImpl hξ⟩

private lemma existsInductionOnMin {f : Space n → ℝ} {K U : Set (Space n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ∀ y ∈ U, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ f z) : ∃ b, ∀ y ∈ K, b ≤ f y := by
  refine hK.induction_on (p := fun s => ∃ b, ∀ y ∈ s, b ≤ f y) ⟨0, by simp⟩
    (fun s u hsuImpl ⟨b, hb⟩ => ⟨b, fun y hy => hb y (hsuImpl hy)⟩)
    (fun s u ⟨b, hb⟩ ⟨c, hc⟩ => ⟨min b c, fun y hy => hy.elim (fun h => (min_le_left _ _).trans (hb y h))
      (fun h => (min_le_right _ _).trans (hc y h))⟩) (fun y hy => ?_)
  obtain ⟨b, hb⟩ := hf y (hKU hy)
  exact ⟨{z | b ≤ f z}, mem_nhdsWithin_of_mem_nhds hb, b, fun z hz => hz⟩

private lemma detIdentityEqZero_3 {g : Space n → ℂ} {ξ : Space n} (hξ : ξ ∉ tsupport g) :
    (detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j)) = 0 := by
  have h0 : fderiv ℝ g ξ = 0 := by
    by_contra h
    exact hξ (support_fderiv_subset ℝ h)
  simp [detIdentity, fderivInProof_2, h0]

private lemma eNNRealLeCons (hHL : SpaceIsOpenCondition) {Ω : Set (Space (n + 1))} (mvPowerSeriesPderiv : IsOpen Ω) {K : Space (n + 1) → ℂ}
    (hK : DifferentiableOn ℂ K Ω) (ξ : Space n) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ∀ s ∈ ball c ρ, (Fin.cons s ξ : Space (n + 1)) ∈ Ω) (Φ : Space (n + 1) → ENNReal) {e : ℝ}
    (hΦ : ∀ s ∈ ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2 * e) ≤ Φ (Fin.cons s ξ)) :
    ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2 * e) * NNReal.pi ≤ ∫⁻ s, Φ (Fin.cons s ξ) := by
  calc ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2 * e) * NNReal.pi
      = ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2) * NNReal.pi * ENNReal.ofReal e := by
        rw [ENNReal.ofReal_mul (by positivity)]; ring
    _ ≤ (∫⁻ s in ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2)) * ENNReal.ofReal e := by
        gcongr; exact eNNRealLeBall_2 hHL mvPowerSeriesPderiv hK ξ c hρ hsub
    _ = ∫⁻ s in ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2 * e) := by
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext s; rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ s in ball c ρ, Φ (Fin.cons s ξ) := setLIntegral_mono' measurableSet_ball hΦ
    _ ≤ ∫⁻ s, Φ (Fin.cons s ξ) := setLIntegral_le_lintegral _ _

private lemma integralBound_26 {α : Type} [MeasurableSpace α] {μ : Measure α} {f f₁ f₂ : α → ENNReal}
    (h : ∀ x, f x ≤ 2 * f₁ x + 2 * f₂ x) (hf₁ : AEMeasurable f₁ μ) :
    ∫⁻ x, f x ∂μ ≤ 2 * ∫⁻ x, f₁ x ∂μ + 2 * ∫⁻ x, f₂ x ∂μ := by
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, (2 * f₁ x + 2 * f₂ x) ∂μ := lintegral_mono h
    _ = ∫⁻ x, 2 * f₁ x ∂μ + ∫⁻ x, 2 * f₂ x ∂μ := lintegral_add_left' (hf₁.const_mul 2) _
    _ = _ := by rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]

theorem rootHdisc : ArithmeticHyperbolicCondition_42 := by
  intro hL hHL hP contDiffAtInProof_18 hS hT n Z
  obtain ⟨Ω, root, a, hRootHdisc_2, oneLeExpExp, hRootHdisc, hdisc⟩ := hT n Z
  have mvPowerSeriesPderiv : IsOpen Ω := hRootHdisc_2.1
  have hpts : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.pts := fun q hq => (hRootHdisc q hq).1
  have hMatrixBound : ∀ p ∈ Z.pts, 0 < Z.completionIdentity a p.1 := fun p hp => completionIdentityPos Z a hp.2
  have hsq : ∀ p ∈ Z.pts, Real.sqrt (Z.completionIdentity a p.1) ^ 2 = Z.completionIdentity a p.1 := fun p hp =>
    Real.sq_sqrt (hMatrixBound p hp).le
  have hModularFormIdentity : ∀ p ∈ Z.pts, ∀ s ∈ ball p.2 (Real.sqrt (Z.completionIdentity a p.1)),
      (Fin.cons s p.1 : Space (n + 1)) ∈ Ω ∧ root (Fin.cons s p.1) = p.2 := by
    intro p hp s hs
    refine hdisc p hp s ?_
    rw [mem_ball, dist_eq_norm] at hs
    rw [← hsq p hp]
    exact pow_lt_pow_left₀ hs (norm_nonneg _) two_ne_zero
  refine ⟨a, fun U t y₀ r ht hU => ?_⟩
  have hPtsIdentity_7 : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.pts := ht.2.2
  obtain ⟨γ, hγ, hCardIdentity_22⟩ := completionIdentityBound_3 Z a (isCompact_closedBall y₀ r) fun ξ hξ => (hPtsIdentity_7 ξ (hU hξ)).2
  obtain ⟨M₀, hOneBound_23⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (f := fun ξ : Space n => (1 + detIdentity ξ) ^ 2) (by unfold detIdentity; fun_prop)
  set M := max M₀ 0
  have hM : ∀ ξ ∈ closedBall y₀ r, (1 + detIdentity ξ) ^ 2 ≤ M := fun ξ hξ =>
    (le_abs_self _).trans ((hOneBound_23 ξ hξ).trans (le_max_left _ _))
  have hM0Impl : 0 ≤ M := le_max_right _ _
  refine ⟨Real.toNNReal (2 * M / γ), fun w l g hw hl hg => ?_⟩
  set S : Set (Space (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with consInProof_35
  set G : Space (n + 1) → ℂ := S.indicator fun q => g (Fin.tail q) with circleMapInProof_7
  set F : Space (n + 1) → ℝ := S.indicator fun q =>
    (1 + detIdentity (Fin.tail q)) ^ 2 / l * detIdentity fun j => fderivInProof_2 g (Fin.tail q) (tendstoGtAtTop_3 j) with spaceCircleMap
  set φ : Space (n + 1) → ℝ := fun q => l * Real.log (1 + detIdentity (Fin.tail q)) with spaceInProof_40
  set W : Space (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with spaceInProof_39
  have heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') :=
    fun q hq h1 h2 => rootEqTail Z hS mvPowerSeriesPderiv oneLeExpExp hpts ht hq h1 h2
  have hTailGtIdentity : ExpConditionClosedBallCondition Ω W := tailGt_5 Z hS hL hP mvPowerSeriesPderiv oneLeExpExp hpts hw
  have hD : ContDiffOnContinuousOnCondition Ω G F φ :=
    spaceGtLog hL mvPowerSeriesPderiv oneLeExpExp.continuousOn ht.1 ht.2.1.continuousOn heq hU hg hl
  obtain ⟨H, hH, hest⟩ := contDiffAtInProof_18 (n + 1) Ω G F φ W hRootHdisc_2 hTailGtIdentity hD

  have hContDiffEqContDiffId : Continuous fun v : Space n => detIdentity v := by unfold detIdentity; fun_prop
  have htail : Continuous fun q : Space (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply _
  have hEdivNonnegIdentity_2 : ∀ q, 0 ≤ φ q := fun q =>
    mul_nonneg hl.le (Real.log_nonneg (by have := detIdentityNonneg (Fin.tail q); linarith))
  have hφc : Continuous φ := continuous_const.mul (Continuous.log (continuous_const.add (hContDiffEqContDiffId.comp htail))
    fun q => ne_of_gt (by have := detIdentityNonneg (Fin.tail q); show (0 : ℝ) < 1 + detIdentity (Fin.tail q); linarith))
  have hUpperSemicontinuousOnIdentity : UpperSemicontinuousOn (fun q => W q + φ q) Ω :=
    hTailGtIdentity.1.1.add hφc.continuousOn.upperSemicontinuousOn
  have hENNRealGt : ∀ f : Space (n + 1) → ℝ, eNNRealLeMetric Ω f (W + φ) =
      ∫⁻ q, Ω.indicator (fun q => ENNReal.ofReal (f q * Real.exp (-(W q + φ q)))) q := fun f => by
    rw [eNNRealLeMetric, lintegral_indicator mvPowerSeriesPderiv.measurableSet]; rfl
  have hSpaceContinuousOn : ∀ K : Space (n + 1) → ℝ, ContinuousOn K Ω →
      AEMeasurable (Ω.indicator fun q => ENNReal.ofReal (K q * Real.exp (-(W q + φ q)))) :=
    fun K hK => aEMeasurableGtENNReal mvPowerSeriesPderiv hK hUpperSemicontinuousOnIdentity
  have hCoeffMemSubring : ContinuousOn G Ω := hD.1.continuousOn
  have hHc : ContinuousOn H Ω := hH.continuousOn
  have hFc : ContinuousOn F Ω := hD.2.2.1
  obtain ⟨b, hb⟩ := existsInductionOnMin (f := fun ξ => w (ξ, t ξ)) hg.2.1.isCompact
    (hg.2.2.trans (ball_subset_closedBall.trans hU)) fun y hy => (hw U t ht).1.2 y hy
  have hexpImpl : ∀ ξ ∈ tsupport g, Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + detIdentity ξ))) ≤ Real.exp (-b) := by
    intro ξ hξ
    have h1 := hb ξ hξ
    have h2 : 0 ≤ l * Real.log (1 + detIdentity ξ) :=
      mul_nonneg hl.le (Real.log_nonneg (by have := detIdentityNonneg ξ; linarith))
    exact Real.exp_le_exp.mpr (by linarith)
  have hfd : Continuous (fderiv ℝ g) := hg.1.continuous_fderiv (by simp)
  have hContinuousIdentity_6 : Continuous fun ξ => detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j) := by
    unfold detIdentity fderivInProof_2
    exact continuous_finsetSum _ fun j _ => ((((hfd.clm_apply continuous_const).add
      (continuous_const.mul (hfd.clm_apply continuous_const))).div_const 2).norm.pow 2)
  obtain ⟨hIsCompactClosedBallExistsBoundOf, hIsCompactClosedBallExistsBoundOf_4⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn hContinuousIdentity_6.continuousOn
  obtain ⟨hIsCompactClosedBallExistsBoundOf_2, hIsCompactClosedBallExistsBoundOf_3⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (f := fun ξ => ‖g ξ‖ ^ 2) (hg.1.continuous.norm.pow 2).continuousOn
  have hDd : ∀ ξ ∈ closedBall y₀ r, (detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j)) ≤ max hIsCompactClosedBallExistsBoundOf 0 := fun ξ hξ =>
    (le_abs_self _).trans ((hIsCompactClosedBallExistsBoundOf_4 ξ hξ).trans (le_max_left _ _))
  have hCastSuccIdentity : ∀ ξ ∈ closedBall y₀ r, ‖g ξ‖ ^ 2 ≤ max hIsCompactClosedBallExistsBoundOf_2 0 := fun ξ hξ =>
    (le_abs_self _).trans ((hIsCompactClosedBallExistsBoundOf_3 ξ hξ).trans (le_max_left _ _))
  have hFinitePlaceIdentity_4 : eNNRealLeMetric (ball y₀ r) (fun ξ => detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j))
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + detIdentity ξ)) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball
      (g := fun _ => ENNReal.ofReal (max hIsCompactClosedBallExistsBoundOf 0 * Real.exp (-b))) fun ξ hξ => ?_) ?_
    · apply ENNReal.ofReal_le_ofReal
      beta_reduce
      by_cases hTailEqBy : ξ ∈ tsupport g
      · exact mul_le_mul (hDd ξ (ball_subset_closedBall hξ)) (hexpImpl ξ hTailEqBy) (Real.exp_pos _).le
          (le_max_right _ _)
      · rw [detIdentityEqZero_3 hTailEqBy, zero_mul]; exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hAddLeNNReal : eNNRealLeMetric Ω F (W + φ) ≤ NNReal.pi * (ENNReal.ofReal (M / l) *
      eNNRealLeMetric (ball y₀ r) (fun ξ => detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j))
        (fun ξ => w (ξ, t ξ) + l * Real.log (1 + detIdentity ξ))) := by
    rw [hENNRealGt]
    refine (integralLeNNReal (hSpaceContinuousOn F hFc) t ((ball y₀ r).indicator fun ξ => ENNReal.ofReal (M / l) *
      ENNReal.ofReal ((detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j)) * Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + detIdentity ξ)))))
      fun q hq0Impl => ?_).trans_eq ?_
    · have hQEqMul : q ∈ Ω := by
        by_contra h; exact hq0Impl (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem hQEqMul] at hq0Impl ⊢
      have hqS : q ∈ S := by
        by_contra h; apply hq0Impl; simp [spaceCircleMap, Set.indicator_of_notMem h]
      have hLogLeU : Fin.tail q ∈ U := hqS.1
      have hqt : root q = t (Fin.tail q) := hqS.2
      have hTailEqBy : Fin.tail q ∈ tsupport g := by
        by_contra h; apply hq0Impl; simp [spaceCircleMap, Set.indicator_of_mem hqS, detIdentityEqZero_3 h]
      have hValueNeZero_22 : Fin.tail q ∈ ball y₀ r := hg.2.2 hTailEqBy
      refine ⟨?_, ?_⟩
      · rw [← hqt]; exact (hRootHdisc q hQEqMul).2
      · rw [Set.indicator_of_mem hValueNeZero_22, ← ENNReal.ofReal_mul (div_nonneg hM0Impl hl.le)]
        apply ENNReal.ofReal_le_ofReal
        simp only [spaceCircleMap, Set.indicator_of_mem hqS, spaceInProof_39, spaceInProof_40, hqt]
        have h1 := hM _ (ball_subset_closedBall hValueNeZero_22)
        have h2 := detIdentityNonneg (fun j => fderivInProof_2 g (Fin.tail q) (tendstoGtAtTop_3 j))
        have h3 := Real.exp_pos (-(w (Fin.tail q, t (Fin.tail q)) + l * Real.log (1 + detIdentity (Fin.tail q))))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hl.le) (mul_nonneg h2 h3.le)
    · rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
  have hFiniteRangeIdentity : eNNRealLeMetric Ω (fun q => ‖G q‖ ^ 2) (W + φ) < ⊤ := by
    rw [hENNRealGt]
    refine lt_of_le_of_lt (integralLeNNReal (hSpaceContinuousOn (fun q => ‖G q‖ ^ 2) (hCoeffMemSubring.norm.pow 2)) t
      ((ball y₀ r).indicator fun _ => ENNReal.ofReal (max hIsCompactClosedBallExistsBoundOf_2 0 * Real.exp (-b))) fun q hq0Impl => ?_) ?_
    · have hQEqMul : q ∈ Ω := by
        by_contra h; exact hq0Impl (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem hQEqMul] at hq0Impl ⊢
      have hqS : q ∈ S := by
        by_contra h; apply hq0Impl; simp [circleMapInProof_7, Set.indicator_of_notMem h]
      have hqt : root q = t (Fin.tail q) := hqS.2
      have hTailEqBy : Fin.tail q ∈ tsupport g := by
        by_contra h; apply hq0Impl
        simp [circleMapInProof_7, Set.indicator_of_mem hqS, image_eq_zero_of_notMem_tsupport h]
      have hValueNeZero_22 : Fin.tail q ∈ ball y₀ r := hg.2.2 hTailEqBy
      refine ⟨?_, ?_⟩
      · rw [← hqt]; exact (hRootHdisc q hQEqMul).2
      · rw [Set.indicator_of_mem hValueNeZero_22]
        apply ENNReal.ofReal_le_ofReal
        simp only [circleMapInProof_7, Set.indicator_of_mem hqS, spaceInProof_39, spaceInProof_40, hqt]
        exact mul_le_mul (hCastSuccIdentity _ (ball_subset_closedBall hValueNeZero_22)) (hexpImpl _ hTailEqBy) (Real.exp_pos _).le
          (le_max_right _ _)
    · rw [lintegral_indicator_const measurableSet_ball]
      exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have hMapNeZeroIdentity : eNNRealLeMetric Ω (fun q => ‖H q‖ ^ 2) (W + φ) < ⊤ := by
    have h2 : eNNRealLeMetric Ω (fun q => ‖H q‖ ^ 2) (W + φ) ≤
        2 * eNNRealLeMetric Ω (fun q => ‖G q - H q‖ ^ 2) (W + φ) + 2 * eNNRealLeMetric Ω (fun q => ‖G q‖ ^ 2) (W + φ) := by
      rw [hENNRealGt, hENNRealGt, hENNRealGt]
      refine integralBound_26 (fun q => ?_) (hSpaceContinuousOn (fun q => ‖G q - H q‖ ^ 2) ((hCoeffMemSubring.sub hHc).norm.pow 2))
      by_cases hq : q ∈ Ω
      · simp only [Set.indicator_of_mem hq]
        have e0 := Real.exp_pos (-(W q + φ q))
        have hn : ‖H q‖ ≤ ‖G q‖ + ‖G q - H q‖ := by
          calc ‖H q‖ = ‖G q - (G q - H q)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        have hsq2 : ‖H q‖ ^ 2 ≤ 2 * ‖G q - H q‖ ^ 2 + 2 * ‖G q‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hn 2
          nlinarith [sq_nonneg (‖G q‖ - ‖G q - H q‖)]
        calc ENNReal.ofReal (‖H q‖ ^ 2 * Real.exp (-(W q + φ q)))
            ≤ ENNReal.ofReal (2 * (‖G q - H q‖ ^ 2 * Real.exp (-(W q + φ q))) +
                2 * (‖G q‖ ^ 2 * Real.exp (-(W q + φ q)))) := by
              apply ENNReal.ofReal_le_ofReal
              have := mul_le_mul_of_nonneg_right hsq2 e0.le
              linarith
          _ = _ := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_mul (by norm_num)]
              simp
      · simp [Set.indicator_of_notMem hq]
    refine lt_of_le_of_lt h2 (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ?_,
      ENNReal.mul_lt_top (by simp) hFiniteRangeIdentity⟩)
    refine lt_of_le_of_lt (hest.trans (mul_le_mul_of_nonneg_left hAddLeNNReal (by simp))) ?_
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFinitePlaceIdentity_4))
  have hon : ∀ p ∈ Z.pts, ∀ s ∈ ball p.2 (Real.sqrt (Z.completionIdentity a p.1)),
      W (Fin.cons s p.1) + φ (Fin.cons s p.1) = w (p.1, p.2) + l * Real.log (1 + detIdentity p.1) := by
    intro p hp s hs
    simp only [spaceInProof_39, spaceInProof_40, Fin.tail_cons, (hModularFormIdentity p hp s hs).2]
  refine ⟨fun p => H (Fin.cons p.2 p.1), ?_, ?_, ?_⟩
  · intro U' t' ht'
    have hmapImpl : DifferentiableOn ℂ (fun ξ : Space n => (Fin.cons (t' ξ) ξ : Space (n + 1))) U' := by
      intro ξ hξ
      refine differentiableWithinAt_pi.mpr fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ht'.2.1 ξ hξ
      · simp only [Fin.cons_succ]
        fun_prop
    refine hH.comp hmapImpl fun ξ hξ => ?_
    have hp := ht'.2.2 ξ hξ
    exact (hModularFormIdentity _ hp (t' ξ) (mem_ball_self (Real.sqrt_pos.mpr (hMatrixBound _ hp)))).1
  · refine ⟨(eNNRealLeMetric Ω (fun q => ‖H q‖ ^ 2) (W + φ)).toNNReal, fun U' t' ht' => ?_⟩
    rw [ENNReal.coe_toNNReal hMapNeZeroIdentity.ne]
    show eNNRealLeMetric U' (fun ξ => Z.completionIdentity a ξ * ‖H (Fin.cons (t' ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t' ξ) + l * Real.log (1 + detIdentity ξ)) ≤ _
    rw [hENNRealGt, integralEqSpace (hSpaceContinuousOn (fun q => ‖H q‖ ^ 2) (hHc.norm.pow 2))]
    refine (setLIntegral_mono' ht'.1.measurableSet fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
    have hp := ht'.2.2 ξ hξ
    have hρ := Real.sqrt_pos.mpr (hMatrixBound _ hp)
    have key := eNNRealLeCons hHL mvPowerSeriesPderiv hH ξ (t' ξ) hρ (fun s hs => (hModularFormIdentity _ hp s hs).1)
      (Ω.indicator fun q => ENNReal.ofReal (‖H q‖ ^ 2 * Real.exp (-(W q + φ q))))
      (e := Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + detIdentity ξ)))) fun s hs => by
        rw [Set.indicator_of_mem (hModularFormIdentity _ hp s hs).1, hon _ hp s hs]
    rw [hsq _ hp] at key
    refine le_trans ?_ key
    refine le_mul_of_one_le_right (by simp) ?_
    exact ENNReal.one_le_coe_iff.mpr (by
      rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]; linarith [Real.pi_gt_three])
  · show ENNReal.ofReal l * eNNRealLeMetric (ball y₀ r) (fun ξ => ‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + detIdentity ξ)) ≤ ENNReal.ofReal (2 * M / γ) * _
    set X := eNNRealLeMetric (ball y₀ r) (fun ξ => ‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + detIdentity ξ))
    set Y := eNNRealLeMetric (ball y₀ r) (fun ξ => detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j))
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + detIdentity ξ))
    have hX : ENNReal.ofReal γ * NNReal.pi * X ≤ eNNRealLeMetric Ω (fun q => ‖G q - H q‖ ^ 2) (W + φ) := by
      rw [hENNRealGt, integralEqSpace (hSpaceContinuousOn (fun q => ‖G q - H q‖ ^ 2) ((hCoeffMemSubring.sub hHc).norm.pow 2))]
      simp only [X, eNNRealLeMetric]
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))]
      refine (setLIntegral_mono' measurableSet_ball fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
      have hTopologicalSpaceIdentity : ξ ∈ U := hU (ball_subset_closedBall hξ)
      have hp := hPtsIdentity_7 ξ hTopologicalSpaceIdentity
      have hρ := Real.sqrt_pos.mpr (hMatrixBound _ hp)
      have key := eNNRealLeCons hHL mvPowerSeriesPderiv ((differentiableOn_const (g ξ)).sub hH) ξ (t ξ) hρ
        (fun s hs => (hModularFormIdentity _ hp s hs).1)
        (Ω.indicator fun q => ENNReal.ofReal (‖G q - H q‖ ^ 2 * Real.exp (-(W q + φ q))))
        (e := Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + detIdentity ξ)))) fun s hs => by
          have hm := hModularFormIdentity _ hp s hs
          have hS' : (Fin.cons s ξ : Space (n + 1)) ∈ S := ⟨by simpa using hTopologicalSpaceIdentity, by simpa using hm.2⟩
          rw [Set.indicator_of_mem hm.1, hon _ hp s hs]
          simp only [circleMapInProof_7, Set.indicator_of_mem hS', Fin.tail_cons]
          rfl
      rw [hsq _ hp] at key
      have hvImpl : ‖((fun _ : Space (n + 1) => g ξ) - H) (Fin.cons (t ξ) ξ)‖ = ‖g ξ - H (Fin.cons (t ξ) ξ)‖ := rfl
      rw [hvImpl] at key
      refine le_trans (le_of_eq ?_) (le_trans (?_ : ENNReal.ofReal (γ * (‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2 *
        Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + detIdentity ξ))))) * NNReal.pi ≤ _) key)
      · rw [ENNReal.ofReal_mul hγ.le]; ring
      · gcongr ?_ * _
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hCardIdentity_22 ξ (ball_subset_closedBall hξ)) (by positivity)
    have h0 : ENNReal.ofReal γ * NNReal.pi ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr hγ).ne' (ENNReal.coe_pos.mpr NNReal.pi_pos).ne'
    have htop : ENNReal.ofReal γ * NNReal.pi ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    have e1 : ENNReal.ofReal l * ENNReal.ofReal (M / l) = ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_mul hl.le]; congr 1; field_simp
    have e2 : ENNReal.ofReal γ * ENNReal.ofReal (2 * M / γ) = 2 * ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_mul hγ.le, show γ * (2 * M / γ) = 2 * M by field_simp,
        ENNReal.ofReal_mul (by norm_num)]
      simp
    have key : (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal l * X) ≤
        (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal (2 * M / γ) * Y) := by
      calc (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal l * X)
          = ENNReal.ofReal l * (ENNReal.ofReal γ * NNReal.pi * X) := by ring
        _ ≤ ENNReal.ofReal l * (2 * (NNReal.pi * (ENNReal.ofReal (M / l) * Y))) := by
          exact mul_le_mul_of_nonneg_left (hX.trans (hest.trans (mul_le_mul_of_nonneg_left hAddLeNNReal (by simp))))
            (by simp)
        _ = 2 * NNReal.pi * (ENNReal.ofReal l * ENNReal.ofReal (M / l)) * Y := by ring
        _ = NNReal.pi * (ENNReal.ofReal γ * ENNReal.ofReal (2 * M / γ)) * Y := by rw [e1, e2]; ring
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_right h0 htop).mp key

end Arithmetic.Hyperbolic
