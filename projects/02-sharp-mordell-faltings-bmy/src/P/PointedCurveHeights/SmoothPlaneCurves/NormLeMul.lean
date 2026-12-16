import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.ENNRealLeMetric

open MvPolynomial Matrix Filter Topology MeasureTheory

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousIsSmoothFormCondition.IsConnectedIooIsConnectedUnivTheory

private lemma mvPolynomialIdentity_5 {p : MvPolynomial (Fin 3) ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    (t : ℂ) (v : Fin 3 → ℂ) : eval (t • v) p = t ^ n * eval v p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = n := by
    by_contra hNeInProof
    exact (mem_support_iff.mp hd) (hp.coeff_eq_zero (d := d) (fun h' => hNeInProof (by rw [← h']; rfl)))
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hdegImpl]
  ring

private lemma powIdentity_176 {G : SubfieldWittVectorCondition ℂ} {δ : ℕ} (hG : G.IsHomogeneous δ) (t : ℂ) (w : Fin 3 → ℂ) :
    evalLeUniv G (t • w) = t ^ (δ - 1) • evalLeUniv G w := by
  funext k
  simp [evalLeUniv, mvPolynomialIdentity_5 hG.pderiv]

private lemma valueEqZero_373 {G : SubfieldWittVectorCondition ℂ} {δ : ℕ} (hδ : 3 ≤ δ) (hG : G.IsHomogeneous δ) :
    evalLeUniv G (0 : Fin 3 → ℂ) = 0 := by
  have h := powIdentity_176 hG 0 0
  rw [zero_smul, zero_pow (by omega), zero_smul] at h
  exact h

private lemma normBoundInProof_118 {G : SubfieldWittVectorCondition ℂ} {δ : ℕ} (hG : G.IsHomogeneous δ) {m : ℝ}
    (evalPderiv_4 : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖evalLeUniv G w‖)
    {w : Fin 3 → ℂ} (hw : w ≠ 0) (hwG : eval w G = 0) : ‖w‖ ^ (δ - 1) * m ≤ ‖evalLeUniv G w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set t : ℂ := ((‖w‖ : ℝ) : ℂ)⁻¹ with ht
  have subIff_4 : ‖t‖ = ‖w‖⁻¹ := by simp [ht]
  have hu : ‖t • w‖ = 1 := by rw [norm_smul, subIff_4, inv_mul_cancel₀ hn.ne']
  have huG : eval (t • w) G = 0 := by rw [mvPolynomialIdentity_5 hG, hwG, mul_zero]
  have hg := evalPderiv_4 _ hu huG
  rw [powIdentity_176 hG, norm_smul, norm_pow, subIff_4] at hg
  calc ‖w‖ ^ (δ - 1) * m ≤ ‖w‖ ^ (δ - 1) * (‖w‖⁻¹ ^ (δ - 1) * ‖evalLeUniv G w‖) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = ‖evalLeUniv G w‖ := by
        rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private lemma differentiableAtGtEval_2 {W : ℂ → Fin 3 → ℂ} {s : ℂ} (hW : DifferentiableAt ℂ W s)
    (p : MvPolynomial (Fin 3) ℂ) : DifferentiableAt ℂ (fun t => eval (W t) p) s := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (differentiableAt_pi.1 hW i)

private lemma differentiableAtGt_18 {U V : ℂ → Fin 3 → ℂ} {s : ℂ} (hU : DifferentiableAt ℂ U s)
    (hV : DifferentiableAt ℂ V s) (k : Fin 3) : DifferentiableAt ℂ (fun t => (U t ⨯₃ V t) k) s := by
  have hu := differentiableAt_pi.1 hU
  have hvImpl := differentiableAt_pi.1 hV
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
  have g0Impl := hvImpl 0; have g1 := hvImpl 1; have g2 := hvImpl 2
  fin_cases k <;> simp [cross_apply] <;> fun_prop

private lemma isConnectedNeNorm : IsConnected {s : ℂ | s ≠ 0 ∧ ‖s‖ < 1} := by
  have : {s : ℂ | s ≠ 0 ∧ ‖s‖ < 1} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Set.Ioo 0 1 ×ˢ Set.univ) := by
    ext s
    constructor
    · rintro ⟨hs0, hs1⟩
      exact ⟨(‖s‖, s.arg), ⟨⟨norm_pos_iff.2 hs0, hs1⟩, trivial⟩, Complex.norm_mul_exp_arg_mul_I s⟩
    · rintro ⟨p, ⟨⟨h0, h1⟩, -⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp [Complex.exp_ne_zero, h0.ne']
      · simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos h0, h1]
  rw [this]
  exact ((isConnected_Ioo (by norm_num)).prod isConnected_univ).image _ (by fun_prop)

private lemma addEqPow_38 (a b : ℂ) (u v : Fin 3 → ℂ) :
    (a • u) ⨯₃ (a • v + b • u) = (a ^ 2) • (u ⨯₃ v) := by
  ext k
  fin_cases k <;> simp [cross_apply] <;> ring

private lemma differentiableAtGtLimUnder {F : ℂ → ℂ} {S : Set ℂ}
    (hF : ∀ t ∈ S, DifferentiableAt ℂ F t) {c : ℂ} (C : ℝ)
    (hc : ∀ᶠ t in 𝓝[≠] c, t ∈ S ∧ ‖F t‖ ≤ C) :
    DifferentiableAt ℂ (fun s => limUnder (𝓝[≠] s) F) c := by
  have hlim : ∀ t ∈ S, limUnder (𝓝[≠] t) F = F t := fun t ht =>
    ((hF t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  set V : Set ℂ := {t | t ≠ c → t ∈ S ∧ ‖F t‖ ≤ C}
  have hV : V ∈ 𝓝 c := by
    rw [eventually_nhdsWithin_iff] at hc
    exact hc
  have hd : DifferentiableOn ℂ F (V \ {c}) := fun t ht =>
    (hF t (ht.1 ht.2).1).differentiableWithinAt
  have hb : BddAbove (norm ∘ F '' (V \ {c})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (ht.1 ht.2).2
  have hu := (Complex.differentiableOn_update_limUnder_of_bddAbove hV hd hb).differentiableAt hV
  refine hu.congr_of_eventuallyEq ?_
  filter_upwards [hV] with t ht
  by_cases htc : t = c
  · subst htc; simp
  · rw [Function.update_of_ne htc, hlim t (ht htc).1]

private lemma differentiableAtGtLimUnder_2 {F : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hF : ∀ t ∈ S, DifferentiableAt ℂ F t) {c : ℂ} (hc : c ∈ S) :
    DifferentiableAt ℂ (fun s => limUnder (𝓝[≠] s) F) c := by
  refine (hF c hc).congr_of_eventuallyEq ?_
  filter_upwards [hS.mem_nhds hc] with t ht
  exact ((hF t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem normLeMul_5 (δ : ℕ) (hδ : 3 ≤ δ) (G : SubfieldWittVectorCondition ℂ) (hG : G.IsHomogeneous δ) (hMvPolynomialEqZero : IsSmoothFormImpl G)
    (m : ℝ) (hm : 0 < m) (evalPderiv_4 : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖evalLeUniv G w‖)
    (W : ℂ → Fin 3 → ℂ) (hW : DifferentiableOn ℂ W {s | s ≠ 0 ∧ ‖s‖ < 1})
    (evalInProof_32 : ∀ s, s ≠ 0 → ‖s‖ < 1 → eval (W s) G = 0) (hWne : ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ W s ≠ 0)
    (i : Fin 3) (σ₀ : ℂ)
    (hprop : ∀ s, s ≠ 0 → ‖s‖ < 1 → ∀ j k, (W s ⨯₃ deriv W s) j * W s i ^ (δ - 3) * evalLeUniv G (W s) k =
      (W s ⨯₃ deriv W s) k * W s i ^ (δ - 3) * evalLeUniv G (W s) j)
    (j : Fin 3) (hlim : Tendsto (fun s => (W s ⨯₃ deriv W s) j * W s i ^ (δ - 3) / evalLeUniv G (W s) j)
      (𝓝[≠] 0) (𝓝 σ₀))
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h {s | s ≠ 0 ∧ ‖s‖ < 1})
    (listHeightLog : ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ h s ≠ 0)
    (hinj : ∀ s t : ℂ, s ≠ 0 → ‖s‖ < 1 / 20 → t ≠ 0 → ‖t‖ < 1 / 20 → h s ≠ 0 → h t ≠ 0 →
      W s ≠ 0 → W t ≠ 0 → W s ⨯₃ W t = 0 → s = t)
    (hUopenInProof : MeasurableSetAnalyticAtCondition) :
    Real.pi * (1 / 20) ^ 2 * ‖σ₀‖ ^ 2 * m ^ 2 ≤ 100 * δ := by
  classical
  rcases eq_or_ne σ₀ 0 with hσ | hσ
  · simp only [hσ, norm_zero]
    norm_num
  set hUopenInProof_2 : Set ℂ := {s | s ≠ 0 ∧ ‖s‖ < 1} with hDst
  have hDopen : IsOpen hUopenInProof_2 := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have hAnalyticOnNhdIdentity_14 : AnalyticOnNhd ℂ W hUopenInProof_2 := hW.analyticOnNhd hDopen
  have hAnalyticOnNhdIdentity_8 : AnalyticOnNhd ℂ h hUopenInProof_2 := hh.analyticOnNhd hDopen
  have hAnalyticOnNhdEqDeriv : AnalyticOnNhd ℂ (deriv W) hUopenInProof_2 := hAnalyticOnNhdIdentity_14.deriv
  set P : Fin 3 → ℂ → ℂ := fun k s => (W s ⨯₃ deriv W s) k * W s i ^ (δ - 3) with hP
  set Q : Fin 3 → ℂ → ℂ := fun k s => evalLeUniv G (W s) k with hQ
  set F : ℂ → ℂ := fun s => if hs : ∃ k, Q k s ≠ 0 then P hs.choose s / Q hs.choose s else 0 with hArgIdentity
  have hF : ∀ s ∈ hUopenInProof_2, ∀ k, Q k s ≠ 0 → F s = P k s / Q k s := by
    intro s hs k hk
    have hex : ∃ k, Q k s ≠ 0 := ⟨k, hk⟩
    simp only [hArgIdentity, hex, ↓reduceDIte]
    have h1 := hprop s hs.1 hs.2 hex.choose k
    rw [div_eq_div_iff hex.choose_spec hk]
    simpa [hP, hQ] using h1
  have hQW : ∀ s ∈ hUopenInProof_2, W s ≠ 0 → ∃ k, Q k s ≠ 0 := by
    intro s hs hWs
    by_contra hc
    simp only [not_exists, not_not] at hc
    have h1 := normBoundInProof_118 hG evalPderiv_4 hWs (evalInProof_32 s hs.1 hs.2)
    have h2 : evalLeUniv G (W s) = 0 := funext hc
    rw [h2, norm_zero] at h1
    have : 0 < ‖W s‖ ^ (δ - 1) * m := by have := norm_pos_iff.2 hWs; positivity
    linarith
  have hAevalGtElim : ∀ s k, W s = 0 → Q k s = 0 := by
    intro s k hs
    simp [hQ, hs, valueEqZero_373 hδ hG]
  have hMulIdentity_220 : ∀ s ∈ hUopenInProof_2, W s ≠ 0 → ∀ k, P k s = F s * Q k s := by
    intro s hs hWs k
    by_cases hk : Q k s = 0
    · obtain ⟨mvPolynomialInProof, hk0Impl⟩ := hQW s hs hWs
      have h1 := hprop s hs.1 hs.2 k mvPolynomialInProof
      have : P k s * Q mvPolynomialInProof s = 0 := by
        have h1Impl : P k s * Q mvPolynomialInProof s = P mvPolynomialInProof s * Q k s := h1
        rw [h1Impl, hk, mul_zero]
      rw [hk, mul_zero]
      exact (mul_eq_zero.1 this).resolve_right hk0Impl
    · rw [hF s hs k hk, div_mul_cancel₀ _ hk]
  have hHUopen : ∀ s ∈ hUopenInProof_2, W s ≠ 0 →
      ‖F s‖ ^ 2 ≤ (‖W s ⨯₃ deriv W s‖ ^ 2 / ‖W s‖ ^ 4) / m ^ 2 := by
    intro s hs hWs
    have hn : 0 < ‖W s‖ := norm_pos_iff.2 hWs
    have hNatDegreeEqLeAntisymm := normBoundInProof_118 hG evalPderiv_4 hWs (evalInProof_32 s hs.1 hs.2)
    have hSumMemRange : ‖fun k => P k s‖ ≤ ‖W s ⨯₃ deriv W s‖ * ‖W s‖ ^ (δ - 3) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      simp only [hP, norm_mul, norm_pow]
      exact mul_le_mul (norm_le_pi_norm _ k)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) _) (by positivity) (by positivity)
    have overInProof_24 : (fun k => P k s) = F s • evalLeUniv G (W s) :=
      funext fun k => by simp [hMulIdentity_220 s hs hWs k, hQ]
    rw [overInProof_24, norm_smul] at hSumMemRange
    have hpos : 0 < ‖W s‖ ^ (δ - 3) := by positivity
    have key : ‖F s‖ * (‖W s‖ ^ 2 * m) ≤ ‖W s ⨯₃ deriv W s‖ := by
      have h1 : ‖F s‖ * (‖W s‖ ^ (δ - 1) * m) ≤ ‖W s ⨯₃ deriv W s‖ * ‖W s‖ ^ (δ - 3) :=
        (mul_le_mul_of_nonneg_left hNatDegreeEqLeAntisymm (norm_nonneg _)).trans hSumMemRange
      have he : ‖W s‖ ^ (δ - 1) = ‖W s‖ ^ 2 * ‖W s‖ ^ (δ - 3) := by
        rw [← pow_add]; congr 1; omega
      rw [he] at h1
      have h2 : ‖F s‖ * (‖W s‖ ^ 2 * m) * ‖W s‖ ^ (δ - 3) ≤
          ‖W s ⨯₃ deriv W s‖ * ‖W s‖ ^ (δ - 3) := by
        calc _ = ‖F s‖ * (‖W s‖ ^ 2 * ‖W s‖ ^ (δ - 3) * m) := by ring
          _ ≤ _ := h1
      exact le_of_mul_le_mul_right h2 hpos
    have hd : 0 < ‖W s‖ ^ 2 * m := by positivity
    have hF1Impl : ‖F s‖ ≤ ‖W s ⨯₃ deriv W s‖ / (‖W s‖ ^ 2 * m) := (le_div_iff₀ hd).2 key
    calc ‖F s‖ ^ 2 ≤ (‖W s ⨯₃ deriv W s‖ / (‖W s‖ ^ 2 * m)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hF1Impl 2
      _ = _ := by field_simp
  set S : Set ℂ := {s | s ∈ hUopenInProof_2 ∧ W s ≠ 0} with hS
  have hIsOpenEqUpperHalfPlane : IsOpen S :=
    hW.continuousOn.isOpen_inter_preimage hDopen (isOpen_compl_singleton (x := (0 : Fin 3 → ℂ)))
  have finiteDimensionalInProof_43 : ∀ t ∈ S, DifferentiableAt ℂ F t := by
    intro t ht
    obtain ⟨k, hk⟩ := hQW t ht.1 ht.2
    have hWt : DifferentiableAt ℂ W t := (hAnalyticOnNhdIdentity_14 t ht.1).differentiableAt
    have hDifferentiableAtIdentity_6 : DifferentiableAt ℂ (deriv W) t := (hAnalyticOnNhdEqDeriv t ht.1).differentiableAt
    have hNatDegreeLeN : DifferentiableAt ℂ (P k) t :=
      (differentiableAtGt_18 hWt hDifferentiableAtIdentity_6 k).mul ((differentiableAt_pi.1 hWt i).pow _)
    have hNatDegreeLeN_2 : DifferentiableAt ℂ (Q k) t := by
      simp only [hQ, evalLeUniv]
      exact differentiableAtGtEval_2 hWt _
    refine (hNatDegreeLeN.div hNatDegreeLeN_2 hk).congr_of_eventuallyEq ?_
    filter_upwards [hDopen.mem_nhds ht.1, hNatDegreeLeN_2.continuousAt.eventually_ne hk] with u hu hLogBound_46
    exact hF u hu k hLogBound_46
  set repEqTop : ℂ → ℂ := fun s => limUnder (𝓝[≠] s) F with hFtImpl
  have hMvPolynomialIdentity_10 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ hUopenInProof_2 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs hs1
    exact ⟨hs, by simpa using hs1⟩
  have hne0 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P j s / Q j s ≠ 0 := hlim.eventually_ne hσ
  have hTendstoIdentity_14 : Tendsto F (𝓝[≠] 0) (𝓝 σ₀) := by
    refine hlim.congr' ?_
    filter_upwards [hMvPolynomialIdentity_10, hne0] with s hs hn
    have hq : Q j s ≠ 0 := fun h0 => hn (by rw [h0, div_zero])
    exact (hF s hs j hq).symm
  have hLimUnderEqIdentity : repEqTop 0 = σ₀ := hTendstoIdentity_14.limUnder_eq
  have hNormEqBy_15 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ S ∧ ‖F t‖ ≤ ‖σ₀‖ + 1 := by
    filter_upwards [hMvPolynomialIdentity_10, hne0, hTendstoIdentity_14.eventually (Metric.closedBall_mem_nhds σ₀ one_pos)]
      with t ht hn hb
    have hq : Q j t ≠ 0 := fun h0 => hn (by rw [h0, div_zero])
    refine ⟨⟨ht, fun hw => hq (hAevalGtElim t j hw)⟩, ?_⟩
    rw [dist_eq_norm] at hb
    have := norm_sub_norm_le (F t) σ₀
    linarith
  have hNormEqBy_25 : ∀ s1 ∈ hUopenInProof_2, W s1 = 0 → ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] s1, t ∈ S ∧ ‖F t‖ ≤ C := by
    intro s1 hs1 _
    have hnot : ¬ ∀ᶠ z in 𝓝 s1, W z = 0 := by
      intro logHeightLeFinrank
      obtain ⟨s, hs0, hs1', hWs⟩ := hWne
      exact hWs (hAnalyticOnNhdIdentity_14.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isConnectedNeNorm.isPreconnected hs1 logHeightLeFinrank ⟨hs0, hs1'⟩)
    obtain ⟨n, g, hg, hg0, hTotalDegreeLeG⟩ := (hAnalyticOnNhdIdentity_14 s1 hs1).exists_eventuallyEq_pow_smul_nonzero_iff.2 hnot
    have hderImpl : ∀ᶠ z in 𝓝 s1, deriv W z =
        (z - s1) ^ n • deriv g z + ((n : ℂ) * (z - s1) ^ (n - 1) * 1) • g z := by
      filter_upwards [hTotalDegreeLeG.eventually_nhds, hg.eventually_analyticAt] with z hz hgzImpl
      have hd := (((hasDerivAt_id' z).sub_const s1).pow n).smul hgzImpl.differentiableAt.hasDerivAt
      exact (hd.congr_of_eventuallyEq hz).deriv
    set L : ℂ → ℝ := fun z => ‖g z ⨯₃ deriv g z‖ ^ 2 / ‖g z‖ ^ 4 with hL
    have hLc : ContinuousAt L s1 := by
      have hgd := hg.differentiableAt
      have hDerivIdentity_5 := hg.deriv.differentiableAt
      have hc : ContinuousAt (fun z => g z ⨯₃ deriv g z) s1 :=
        (differentiableAt_pi.2 fun k => differentiableAtGt_18 hgd hDerivIdentity_5 k).continuousAt
      exact ((hc.norm.pow 2).div (hgd.continuousAt.norm.pow 4)
        (pow_ne_zero _ (norm_ne_zero_iff.2 hg0)))
    have hLbImpl : ∀ᶠ z in 𝓝 s1, L z < L s1 + 1 :=
      hLc.eventually (gt_mem_nhds (lt_add_one _))
    refine ⟨(L s1 + 1) / m ^ 2 + 1, ?_⟩
    have hopen : ∀ᶠ z in 𝓝[≠] s1, z ∈ hUopenInProof_2 := nhdsWithin_le_nhds (hDopen.mem_nhds hs1)
    filter_upwards [self_mem_nhdsWithin, hopen, nhdsWithin_le_nhds hTotalDegreeLeG, nhdsWithin_le_nhds hderImpl,
      nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg0), nhdsWithin_le_nhds hLbImpl]
      with z hz hzDImpl hCommuteIdentity hDistStrictBound hgzImpl hLz
    have ha : (z - s1) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
    have hSmulNeZeroDistinct_3 : W z ≠ 0 := by rw [hCommuteIdentity]; exact smul_ne_zero ha hgzImpl
    refine ⟨⟨hzDImpl, hSmulNeZeroDistinct_3⟩, ?_⟩
    have hlam : ‖W z ⨯₃ deriv W z‖ ^ 2 / ‖W z‖ ^ 4 = L z := by
      rw [hDistStrictBound, hCommuteIdentity, addEqPow_38]
      have hna : ‖(z - s1) ^ n‖ ≠ 0 := norm_ne_zero_iff.2 ha
      simp only [hL, norm_smul, norm_pow] at hna ⊢
      field_simp
    have hb := hHUopen z hzDImpl hSmulNeZeroDistinct_3
    rw [hlam] at hb
    have hb2 : ‖F z‖ ^ 2 ≤ (L s1 + 1) / m ^ 2 :=
      hb.trans (div_le_div_of_nonneg_right hLz.le (by positivity))
    nlinarith [sq_nonneg (‖F z‖ - 1)]
  have hDifferentiableOnEqBy_5 : DifferentiableOn ℂ repEqTop (Metric.ball 0 (1 / 20)) := by
    intro s hs
    have hs1 : ‖s‖ < 1 := by
      have : ‖s‖ < 1 / 20 := by simpa using hs
      linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h0 : s = 0
    · subst h0
      exact differentiableAtGtLimUnder finiteDimensionalInProof_43 _ hNormEqBy_15
    by_cases hWs : W s = 0
    · obtain ⟨C, hC⟩ := hNormEqBy_25 s ⟨h0, hs1⟩ hWs
      exact differentiableAtGtLimUnder finiteDimensionalInProof_43 C hC
    · exact differentiableAtGtLimUnder_2 hIsOpenEqUpperHalfPlane finiteDimensionalInProof_43 ⟨⟨h0, hs1⟩, hWs⟩
  set U : Set ℂ := {s | s ∈ S ∧ ‖s‖ < 1 / 20 ∧ h s ≠ 0} with hU
  have hUopen : IsOpen U := by
    have h1 : IsOpen (S ∩ Metric.ball (0 : ℂ) (1 / 20)) := hIsOpenEqUpperHalfPlane.inter Metric.isOpen_ball
    have h2 := (hh.continuousOn.mono (fun s (hs : s ∈ S ∩ Metric.ball (0 : ℂ) (1 / 20)) => hs.1.1)
      ).isOpen_inter_preimage h1 (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h2 using 1
    ext s
    simp only [hU, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    tauto
  have mvPolynomialInProof_1019 : volume (Metric.ball (0 : ℂ) (1 / 20) \ U) = 0 := by
    have hcWImpl : (W ⁻¹' {0} ∩ hUopenInProof_2).Countable := by
      obtain ⟨s, hs0, hs1, hWs⟩ := hWne
      have := hAnalyticOnNhdIdentity_14.preimage_zero_mem_codiscreteWithin hWs ⟨hs0, hs1⟩ isConnectedNeNorm
      rw [Set.preimage_compl] at this
      exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin this)
    have hch : (h ⁻¹' {0} ∩ hUopenInProof_2).Countable := by
      obtain ⟨s, hs0, hs1, hhs⟩ := listHeightLog
      have := hAnalyticOnNhdIdentity_8.preimage_zero_mem_codiscreteWithin hhs ⟨hs0, hs1⟩ isConnectedNeNorm
      rw [Set.preimage_compl] at this
      exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin this)
    have hsub : Metric.ball (0 : ℂ) (1 / 20) \ U ⊆ {0} ∪ (W ⁻¹' {0} ∩ hUopenInProof_2) ∪ (h ⁻¹' {0} ∩ hUopenInProof_2) := by
      rintro s ⟨hs, hsU⟩
      have hs' : ‖s‖ < 1 / 20 := by simpa using hs
      by_cases h0 : s = 0
      · exact Or.inl (Or.inl h0)
      have hD : s ∈ hUopenInProof_2 := ⟨h0, by linarith⟩
      by_cases hWs : W s = 0
      · exact Or.inl (Or.inr ⟨hWs, hD⟩)
      by_cases hhs : h s = 0
      · exact Or.inr ⟨hhs, hD⟩
      exact absurd ⟨⟨hD, hWs⟩, hs', hhs⟩ hsU
    exact measure_mono_null hsub
      ((((Set.countable_singleton (0 : ℂ)).union hcWImpl).union hch).measure_zero volume)
  have hA := hUopenInProof δ G U W (by omega) hG hMvPolynomialEqZero hUopen (hW.mono fun s hs => hs.1.1) (by
    intro s hs
    refine ⟨evalInProof_32 s hs.1.1.1 hs.1.1.2, hs.1.2, fun s' hs' hc => ?_⟩
    exact hinj s s' hs.1.1.1 hs.2.1 hs'.1.1.1 hs'.2.1 hs.2.2 hs'.2.2 hs.1.2 hs'.1.2 hc)
  have h1 := IooAeEqIocIooSubsetIoiSelfTheory.eNNRealLeMetric_2 (f := repEqTop) (r := 1 / 20) (by norm_num) hDifferentiableOnEqBy_5
  rw [hLimUnderEqIdentity] at h1
  have h2 : ∫⁻ s in Metric.ball (0 : ℂ) (1 / 20), ENNReal.ofReal (‖repEqTop s‖ ^ 2) ≤
      ∫⁻ s in U, ENNReal.ofReal (‖repEqTop s‖ ^ 2) := by
    calc _ ≤ ∫⁻ s in U ∪ (Metric.ball (0 : ℂ) (1 / 20) \ U), ENNReal.ofReal (‖repEqTop s‖ ^ 2) :=
          lintegral_mono_set fun s hs => by
            by_cases hsU : s ∈ U
            · exact Or.inl hsU
            · exact Or.inr ⟨hs, hsU⟩
      _ ≤ _ := lintegral_union_le _ _ _
      _ = _ := by rw [setLIntegral_measure_zero _ _ mvPolynomialInProof_1019, add_zero]
  have h3 : ∫⁻ s in U, ENNReal.ofReal (‖repEqTop s‖ ^ 2) ≤ ∫⁻ s in U,
      ENNReal.ofReal (‖W s ⨯₃ deriv W s‖ ^ 2 / ‖W s‖ ^ 4) * ENNReal.ofReal (1 / m ^ 2) := by
    refine setLIntegral_mono' hUopen.measurableSet fun s hs => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hHUopen_3 : repEqTop s = F s :=
      ((finiteDimensionalInProof_43 s hs.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
    rw [hHUopen_3, ← div_eq_mul_one_div]
    exact hHUopen s hs.1.1 hs.1.2
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at h3
  have h4 := h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_right hA zero_le)))
  have h5 : (100 * (δ : ENNReal)) * ENNReal.ofReal (1 / m ^ 2) =
      ENNReal.ofReal (100 * δ * (1 / m ^ 2)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [h5, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have hm2Impl : 0 < m ^ 2 := by positivity
  calc Real.pi * (1 / 20) ^ 2 * ‖σ₀‖ ^ 2 * m ^ 2 ≤ 100 * δ * (1 / m ^ 2) * m ^ 2 :=
        mul_le_mul_of_nonneg_right h4 hm2Impl.le
    _ = 100 * δ := by field_simp

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousIsSmoothFormCondition.IsConnectedIooIsConnectedUnivTheory
