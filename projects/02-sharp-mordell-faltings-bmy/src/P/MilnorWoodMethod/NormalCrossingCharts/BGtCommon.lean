import P.MilnorWoodMethod.NormalCrossingCharts.Isomorphic

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space)

variable {X : Type} {n : ℕ}

private theorem isCoveringMapOnUniv [TopologicalSpace X] (s : Set X) : IsCoveringMapOn (id : X → X) s := by
  intro x _
  have : Subsingleton ((id : X → X) ⁻¹' {x}) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let H : (id : X → X) ⁻¹' univ ≃ₜ ↥(univ : Set X) × ↥((id : X → X) ⁻¹' {x}) :=
    { toFun := fun y => (⟨y.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, H, fun _ => rfl⟩

private theorem isEvenlyCoveredToIsEvenlyCovered [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) : U.ChartMvPolynomialChartAtSourceData id 1 :=
  ⟨isCoveringMapOnUniv _, fun x _ => by simp⟩

private def submoduleInProof_277 (c : Space n) (r : ℝ) (ξ : Space n) : ℝ := min 1 (max 0 (3 - 2 * dist ξ c / r))

private theorem continuousSubmoduleInProof_2 (c : Space n) (r : ℝ) : Continuous (submoduleInProof_277 c r) := by
  unfold submoduleInProof_277; fun_prop

private theorem submoduleNonneg_8 (c : Space n) (r : ℝ) (ξ : Space n) : 0 ≤ submoduleInProof_277 c r ξ :=
  le_min zero_le_one (le_max_left _ _)

private theorem submoduleLeOne_5 (c : Space n) (r : ℝ) (ξ : Space n) : submoduleInProof_277 c r ξ ≤ 1 := min_le_left _ _

private theorem submoduleEqOne_4 {c ξ : Space n} {r : ℝ} (hr : 0 < r) (h : dist ξ c ≤ r) : submoduleInProof_277 c r ξ = 1 := by
  have : 2 * dist ξ c / r ≤ 2 := by rw [div_le_iff₀ hr]; linarith
  exact min_eq_left (le_max_of_le_right (by linarith))

private theorem submoduleEqZero_16 {c ξ : Space n} {r : ℝ} (hr : 0 < r) (h : 3 / 2 * r ≤ dist ξ c) :
    submoduleInProof_277 c r ξ = 0 := by
  have : 3 ≤ 2 * dist ξ c / r := by rw [le_div_iff₀ hr]; linarith
  unfold submoduleInProof_277
  rw [max_eq_left (by linarith)]
  exact min_eq_right zero_le_one

open Classical in
private def ValuationAlgebraMapNatTraceDualData.eNNRealOfReal_5 (T : ValuationAlgebraMapNatTraceDualData X n) (F : X → ℝ) (x : X) : ℝ≥0∞ :=
  if x ∈ T.V.Ω ∧ T.ι (T.V.p x) = x then ENNReal.ofReal (submoduleInProof_277 T.c T.r (T.V.p x) * F x) else 0

variable [TopologicalSpace X]

private theorem ValuationAlgebraMapNatTraceDualData.continuousOnInProof_12 (fderivIdentity_2 : FderivMvPolynomialCondition) (remInProof : TopologicalSpaceT2SpaceCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n}
    {T : ValuationAlgebraMapNatTraceDualData X n} (hT : T.MonoMonotoneFiniteSetoidData U) {F : X → ℝ} (hF : ContinuousOn F T.V.Ω) :
    ContinuousOn (T.eNNRealOfReal_5 F) T.V.Ω := by
  have hSubmoduleIdentity_9 := hT.1
  have hr : 0 < T.r := hT.2.1
  have circleMapInProof_4 := hT.2.2
  have hSLImpl := fderivIdentity_2 n X T.V hSubmoduleIdentity_9.1
  have hpc : ContinuousOn T.V.p T.V.Ω := hSLImpl.1
  have hloc := hSLImpl.2.2.2.1
  have : T2Space T.V.Ω := (remInProof n X T.V hSubmoduleIdentity_9.1).1.1
  intro x hx
  have hpx : ContinuousWithinAt T.V.p T.V.Ω x := hpc x hx
  by_cases hb : T.V.p x ∈ ball T.c (2 * T.r)
  · have hdom : T.V.p x ∈ T.mvPolynomialEqAdjoin := ⟨hb, hSubmoduleIdentity_9.1.2.1 x hx⟩
    by_cases hι : T.ι (T.V.p x) = x
    · have logHeightLeFinrank : ∀ᶠ y in 𝓝[T.V.Ω] x, T.ι (T.V.p y) = y := by
        have := hloc T.mvPolynomialEqAdjoin T.ι circleMapInProof_4 (T.V.p x) hdom
        rwa [hι] at this
      have hcont : ContinuousWithinAt (fun y => ENNReal.ofReal (submoduleInProof_277 T.c T.r (T.V.p y) * F y)) T.V.Ω x :=
        ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (((continuousSubmoduleInProof_2 T.c T.r).continuousAt.comp_continuousWithinAt hpx).mul (hF x hx))
      refine hcont.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [logHeightLeFinrank, self_mem_nhdsWithin] with y hy hIntermediateFieldEqBy
        simp [ValuationAlgebraMapNatTraceDualData.eNNRealOfReal_5, hy, hIntermediateFieldEqBy]
      · simp [ValuationAlgebraMapNatTraceDualData.eNNRealOfReal_5, hι, hx]
    · have hx' : T.ι (T.V.p x) ∈ T.V.Ω := (circleMapInProof_4.2.2 _ hdom).1
      have hdisj : Disjoint (𝓝[T.V.Ω] x) (𝓝[T.V.Ω] (T.ι (T.V.p x))) := by
        have hNeInProof : (⟨x, hx⟩ : T.V.Ω) ≠ ⟨T.ι (T.V.p x), hx'⟩ := fun h => hι (congrArg Subtype.val h).symm
        have := (Filter.disjoint_map Subtype.val_injective).2 (disjoint_nhds_nhds.2 hNeInProof)
        rwa [map_nhds_subtype_val, map_nhds_subtype_val] at this
      have hMemNhdsIdentity_3 : T.mvPolynomialEqAdjoin ∈ 𝓝 (T.V.p x) := circleMapInProof_4.1.mem_nhds hdom
      have htend : Tendsto (fun y => T.ι (T.V.p y)) (𝓝[T.V.Ω] x) (𝓝[T.V.Ω] (T.ι (T.V.p x))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((circleMapInProof_4.2.1.continuousAt hMemNhdsIdentity_3).tendsto).comp hpx
        · filter_upwards [hpx hMemNhdsIdentity_3] with y hy
          exact (circleMapInProof_4.2.2 _ hy).1
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hdisj
      have logHeightLeFinrank : ∀ᶠ y in 𝓝[T.V.Ω] x, T.eNNRealOfReal_5 F y = 0 := by
        filter_upwards [hA, htend hB] with y hyA hyBImpl
        have hNeInProof : T.ι (T.V.p y) ≠ y := fun h => hAB.ne_of_mem hyA hyBImpl h.symm
        simp [ValuationAlgebraMapNatTraceDualData.eNNRealOfReal_5, hNeInProof]
      have h0 : T.eNNRealOfReal_5 F x = 0 := by simp [ValuationAlgebraMapNatTraceDualData.eNNRealOfReal_5, hι]
      exact continuousWithinAt_const.congr_of_eventuallyEq logHeightLeFinrank h0
  · have hopen : IsOpen {ξ : Space n | 3 / 2 * T.r < dist ξ T.c} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hmem : T.V.p x ∈ {ξ : Space n | 3 / 2 * T.r < dist ξ T.c} := by
      simp only [mem_ball, not_lt] at hb
      show 3 / 2 * T.r < dist (T.V.p x) T.c
      linarith
    have logHeightLeFinrank : ∀ᶠ y in 𝓝[T.V.Ω] x, T.eNNRealOfReal_5 F y = 0 := by
      filter_upwards [hpx (hopen.mem_nhds hmem)] with y hy
      simp [ValuationAlgebraMapNatTraceDualData.eNNRealOfReal_5, submoduleEqZero_16 hr (le_of_lt hy)]
    have h0 : T.eNNRealOfReal_5 F x = 0 := by simp [ValuationAlgebraMapNatTraceDualData.eNNRealOfReal_5, submoduleEqZero_16 hr (le_of_lt hmem)]
    exact continuousWithinAt_const.congr_of_eventuallyEq logHeightLeFinrank h0

omit [TopologicalSpace X] in
private theorem ValuationAlgebraMapNatTraceDualData.eNNRealBound_38 {T : ValuationAlgebraMapNatTraceDualData X n}
    (hΔ : ∀ x ∈ T.V.Ω, MvPolynomial.eval (T.V.p x) T.V.Δ ≠ 0) (hr : 0 < T.r) (F : X → ℝ) :
    T.V.eNNRealLeMetric (T.eNNRealOfReal_5 F) ≤ ∫⁻ ζ in T.mvPolynomialEqAdjoin, ENNReal.ofReal (F (T.ι ζ)) := by
  refine le_trans (lintegral_mono fun ξ => ?_) (lintegral_indicator_le _ _)
  have key : ∀ x : T.V.detLogIff ξ, T.eNNRealOfReal_5 F x ≠ 0 →
      T.ι ξ = x.1 ∧ T.eNNRealOfReal_5 F x ≤ T.mvPolynomialEqAdjoin.indicator (fun ζ => ENNReal.ofReal (F (T.ι ζ))) ξ := by
    intro x hx
    have icc_27 : x.1 ∈ T.V.Ω := x.2.1
    have hpx : T.V.p x.1 = ξ := x.2.2
    unfold ValuationAlgebraMapNatTraceDualData.eNNRealOfReal_5 at hx ⊢
    split_ifs at hx ⊢ with hc
    · rw [hpx] at hc hx ⊢
      have hCutEqMin : submoduleInProof_277 T.c T.r ξ ≠ 0 := fun h => hx (by rw [h, zero_mul, ENNReal.ofReal_zero])
      have hlt : dist ξ T.c < 3 / 2 * T.r := by
        by_contra h
        exact hCutEqMin (submoduleEqZero_16 hr (not_lt.1 h))
      have hdom : ξ ∈ T.mvPolynomialEqAdjoin := ⟨mem_ball.2 (by linarith), hpx ▸ hΔ x.1 icc_27⟩
      refine ⟨hc.2, ?_⟩
      rw [indicator_of_mem hdom, hc.2, ENNReal.ofReal_mul (submoduleNonneg_8 _ _ _)]
      exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.2 (submoduleLeOne_5 _ _ _))
    · exact absurd rfl hx
  by_cases h : ∃ x : T.V.detLogIff ξ, T.eNNRealOfReal_5 F x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := h
    rw [tsum_eq_single x₀ fun x hx => by
      by_contra h'
      exact hx (Subtype.ext ((key x h').1.symm.trans (key x₀ hx₀).1))]
    exact (key x₀ hx₀).2
  · push Not at h
    simp [h]

private theorem ValuationAlgebraMapNatTraceDualData.topStrictBound_5 (bGt : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} {T : ValuationAlgebraMapNatTraceDualData X n} (hU : U.IsConnectedCondition)
    (hT : T.MonoMonotoneFiniteSetoidData U) {G : X → ℝ} (hG : ContinuousOn G U.Ω)
    (hfin : ∫⁻ ζ in T.mvPolynomialEqAdjoin, ENNReal.ofReal (G (T.ι ζ) / ‖T.J (T.ι ζ)‖ ^ 2) < ⊤) :
    U.eNNRealLeMetric (T.eNNRealOfReal_5 G) < ⊤ := by
  have hSubmoduleIdentity_9 := hT.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, mvPowerSeriesPderiv, -⟩ := hSubmoduleIdentity_9.2.2.1
    rw [mvPowerSeriesPderiv]
    exact fun x hx => hx.1
  have hJ0Impl : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := hSubmoduleIdentity_9.2.2.2.2.2.1
  have hJcImpl : ContinuousOn T.J T.V.Ω := (bGt.fderivIdentity_2 n X T.V hSubmoduleIdentity_9.1).2.2.2.2.2.1 T.J hSubmoduleIdentity_9.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => G x / ‖T.J x‖ ^ 2) T.V.Ω :=
    (hG.mono hVU).div (hJcImpl.norm.pow 2) fun x hx => pow_ne_zero _ (norm_ne_zero_iff.2 (hJ0Impl x hx))
  have hcont := T.continuousOnInProof_12 bGt.fderivIdentity_2 bGt.mass hT hF
  have key := ((bGt.change n X U T.V T.J hU hSubmoduleIdentity_9).2.2.2 X id 1 (isEvenlyCoveredToIsEvenlyCovered U)).2.2.2.1 _ hcont
  have heq : (fun x => ‖T.J (id x)‖ₑ ^ 2 * T.eNNRealOfReal_5 (fun x => G x / ‖T.J x‖ ^ 2) x) = T.eNNRealOfReal_5 G := by
    funext x
    unfold ValuationAlgebraMapNatTraceDualData.eNNRealOfReal_5
    split_ifs with h
    · have hJImpl := hJ0Impl x h.1
      rw [id, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · exact mul_zero _
  calc U.eNNRealLeMetric (T.eNNRealOfReal_5 G) = (U.pull id).eNNRealLeMetric _ := by rw [← heq]; rfl
    _ = T.V.eNNRealLeMetric (T.eNNRealOfReal_5 fun x => G x / ‖T.J x‖ ^ 2)    := key.symm
    _ ≤ _ := T.eNNRealBound_38 (fun x hx => hSubmoduleIdentity_9.1.2.1 x           hx) hT.2.1 _
    _ < ⊤ := hfin

private theorem measurableGtSum (remInProof : TopologicalSpaceT2SpaceCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition)
    {g : X → ℝ≥0∞} {W : Set X} (hW : ∀ x ∈ W, W ∈ 𝓝[U.Ω] x) (hg : ContinuousOn g W)
    (h0 : ∀ x ∈ U.Ω, x ∉ W → g x = 0) : Measurable fun ξ => ∑' x : U.detLogIff ξ, g x := by
  classical
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (remInProof n X U hU).1.2.2.2
  refine (hμ g ?_).1
  have hW' : IsOpen (Subtype.val ⁻¹' W : Set U.Ω) := isOpen_iff_mem_nhds.2 fun y hy => by
    have := hW y.1 hy
    rwa [← map_nhds_subtype_val] at this
  have : U.Ω.domRestrict g = (Subtype.val ⁻¹' W : Set U.Ω).piecewise (U.Ω.domRestrict g) 0 := by
    funext y
    by_cases hy : y.1 ∈ W
    · simp [Set.piecewise, hy]
    · simp [Set.piecewise, hy, h0 y.1 y.2 hy]
  rw [this]
  exact ContinuousOn.measurable_piecewise (hg.comp continuous_subtype_val.continuousOn fun y hy => hy)
    continuousOn_const hW'.measurableSet

theorem bGtCommon : ExpConditionCondition_13 := by
  intro bGt common n N X _ U T G hU hcov hG hfin
  have hdiscInProof_2 := hcov.1
  have hfinite : ∀ γ, U.eNNRealLeMetric ((T γ).eNNRealOfReal_5 G) < ⊤ := fun γ =>
    (T γ).topStrictBound_5 bGt hU (hdiscInProof_2 γ) hG (hfin γ)
  have hClosureEqBy := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hdiscInProof_2 γ).1
  have hmeas : ∀ γ, Measurable fun ξ => ∑' x : U.detLogIff ξ, (T γ).eNNRealOfReal_5 G x := by
    intro γ
    have hSubmoduleIdentity_9 := (hdiscInProof_2 γ).1
    have hVU : (T γ).V.Ω ⊆ U.Ω := by
      obtain ⟨h, -, mvPowerSeriesPderiv, -⟩ := hSubmoduleIdentity_9.2.2.1
      rw [mvPowerSeriesPderiv]
      exact fun x hx => hx.1
    refine measurableGtSum bGt.mass hU.1 (hClosureEqBy.2.1 γ)
      ((T γ).continuousOnInProof_12 bGt.fderivIdentity_2 bGt.mass (hdiscInProof_2 γ) (hG.mono hVU)) fun x _ hx => ?_
    simp [ValuationAlgebraMapNatTraceDualData.eNNRealOfReal_5, hx]
  have hae : ∀ᵐ ξ, ξ ∉ U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (T γ).V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 hClosureEqBy.1
  calc U.eNNRealLeMetric (fun x => ENNReal.ofReal (G x))
      ≤ ∫⁻ ξ, ∑ γ, ∑' x : U.detLogIff ξ, (T γ).eNNRealOfReal_5 G x := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ξ hξ
        rw [← Summable.tsum_finsetSum fun γ _ => ENNReal.summable]
        refine ENNReal.tsum_le_tsum fun x => ?_
        have hx : x.1 ∈ U.Ω := x.2.1
        have hallImpl : ∀ γ, x.1 ∈ (T γ).V.Ω := by
          intro γ
          by_contra h
          exact hξ ⟨x.1, ⟨hx, γ, h⟩, x.2.2⟩
        obtain ⟨γ, hball, hι⟩ := hcov.2 x.1 hx hallImpl
        have hγ : (T γ).eNNRealOfReal_5 G x = ENNReal.ofReal (G x) := by
          simp only [ValuationAlgebraMapNatTraceDualData.eNNRealOfReal_5, hallImpl γ, hι, and_self, ite_true]
          rw [submoduleEqOne_4 (hdiscInProof_2 γ).2.1 (mem_ball.1 hball).le, one_mul]
        rw [← hγ]
        exact Finset.single_le_sum (f := fun γ => (T γ).eNNRealOfReal_5 G x) (fun _ _ => bot_le)
          (Finset.mem_univ γ)
    _ = ∑ γ, U.eNNRealLeMetric ((T γ).eNNRealOfReal_5 G) := lintegral_finsetSum _ fun γ _ => hmeas γ
    _ < ⊤ := ENNReal.sum_lt_top.2 fun γ _ => hfinite γ

end Arithmetic.MilnorWood.CoversAndRothBounds
