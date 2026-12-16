import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ArithmeticHyperbolic
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.IntegralIdentity
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.DifferentiableAtIndicator


noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic

variable {n : ℕ}

open BddAboveRangeOfHasCompactSupportTheory CircleAverageCompCommIntegralCompTheory ApplyContinuousLinearMapContinuousTheory

private theorem closedBallInclusion {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {y : Space n} {r : ℝ} (hr : 0 ≤ r)
    (hy : closedBall y r ⊆ Ω) : ∃ δ > 0, closedBall y (r + δ) ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall y r).exists_cthickening_subset_open mvPowerSeriesPderiv hy
  exact ⟨δ, hδ, by rwa [cthickening_closedBall hδ.le hr, add_comm] at hsub⟩

private theorem indicatorIdentity_32 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) (hValuationIdentity_2 : SpaceIsOpenCondition_3)
    {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω) {u : Space n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (fderivInProof_21 : ∀ θ, ContDiffHasCompactSupportCondition Ω θ → ∀ j, ∫ y in Ω, u y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : Space n} (hy : closedBall y (s + t) ⊆ Ω) :
    arithmeticHyperbolic_10 ρ s (Ω.indicator u) y =
      ∫ x, (∫ z, arithmeticHyperbolic_12 ρ t y z * arithmeticHyperbolic_12 ρ s z x) • Ω.indicator u x := by
  obtain ⟨δ, hδ, hAlgebraMapIdentity_49⟩ := closedBallInclusion mvPowerSeriesPderiv (by positivity) hy
  set hIsSymmEqMatrix_2 : Set (Space n) := {z | ∃ ε > 0, closedBall z (s + ε) ⊆ Ω} with spaceClosedBall
  have hIsOpenEqBy : IsOpen hIsSymmEqMatrix_2 := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ε, hε, hz⟩
    refine ⟨ε / 2, half_pos hε, fun w hw => ⟨ε / 2, half_pos hε, ?_⟩⟩
    refine (closedBall_subset_closedBall' ?_).trans hz
    rw [mem_ball] at hw
    linarith
  have hdiff : DifferentiableOn ℂ (arithmeticHyperbolic_10 ρ s (Ω.indicator u)) hIsSymmEqMatrix_2 := by
    rintro z ⟨ε, hε, hz⟩
    exact (differentiableAtIndicator hρ mvPowerSeriesPderiv hu fderivInProof_21 hs
      ((closedBall_subset_closedBall (by linarith)).trans hz)).differentiableWithinAt
  have hball : closedBall y t ⊆ hIsSymmEqMatrix_2 := by
    intro z hz
    refine ⟨δ, hδ, (closedBall_subset_closedBall' ?_).trans hAlgebraMapIdentity_49⟩
    rw [mem_closedBall] at hz
    linarith
  have algebraMapInProof_147 := integralIdentity_31 hValuationIdentity_2 hρ hIsOpenEqBy hdiff ht hball
  rw [← integralIdentity_39 ht] at algebraMapInProof_147
  rw [← algebraMapInProof_147]
  have hsupp : Function.support (arithmeticHyperbolic_12 ρ t y) ⊆ closedBall y t := by
    intro x hx
    by_contra hx'
    rw [mem_closedBall, not_le] at hx'
    exact hx (valueEqZero_416 hρ ht hx'.le)
  have hTsupportIdentity_2 : tsupport (arithmeticHyperbolic_12 ρ t y) ⊆ closedBall y t :=
    closure_minimal hsupp isClosed_closedBall
  refine indicatorIdentity_14 hρ mvPowerSeriesPderiv hu hs
    ((continuousGt_11 hρ t).comp (continuous_const.prodMk continuous_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y t) hsupp) ?_
  refine (cthickening_subset_of_subset s hTsupportIdentity_2).trans ?_
  rw [cthickening_closedBall hs.le ht.le]
  simpa [add_comm] using hy

private theorem indicatorIdentity_30 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) (hValuationIdentity_2 : SpaceIsOpenCondition_3) {Ω : Set (Space n)}
    (mvPowerSeriesPderiv : IsOpen Ω) {u : Space n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (fderivInProof_21 : ∀ θ, ContDiffHasCompactSupportCondition Ω θ → ∀ j, ∫ y in Ω, u y * fderivInProof_2 θ y (tendstoGtAtTop_3 j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : Space n} (hy : closedBall y (s + t) ⊆ Ω) :
    arithmeticHyperbolic_10 ρ s (Ω.indicator u) y = arithmeticHyperbolic_10 ρ t (Ω.indicator u) y := by
  rw [indicatorIdentity_32 hρ hValuationIdentity_2 mvPowerSeriesPderiv hu fderivInProof_21 hs ht hy,
    indicatorIdentity_32 hρ hValuationIdentity_2 mvPowerSeriesPderiv hu fderivInProof_21 ht hs (by rwa [add_comm])]
  simp_rw [integralIdentity_40 (ρ := ρ) s t]

private theorem tendstoGtIntegral_4 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {ψ : Space n → ℝ} (hψ : Continuous ψ)
    {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) (x : Space n) :
    Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝[>] 0) (𝓝 (ψ x)) := by
  have continuousInProof_99 : Continuous ρ := hρ.1.continuous
  have integrableInProof_22 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  have hlim : Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝 0) (𝓝 (∫ ζ, ρ ζ * ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ζ => ρ ζ * M) ?_ ?_ (integrableInProof_22.mul_const M) ?_
    · exact Eventually.of_forall fun s => Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun s => Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · refine Eventually.of_forall fun ζ => ?_
      have : Continuous fun s : ℝ => ρ ζ * ψ (x + s • ζ) :=
        continuous_const.mul (hψ.comp (continuous_const.add (continuous_id.smul continuous_const)))
      simpa using this.tendsto 0
  rw [integral_mul_const, hρ.2.2.2.1, one_mul] at hlim
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

private theorem tendstoGtIndicator_2 {ρ : Space n → ℝ} (hρ : ContDiffTsupportCondition ρ) {Ω : Set (Space n)}
    (mvPowerSeriesPderiv : IsOpen Ω) {u : Space n → ℂ} (hu : LocallyIntegrableOn u Ω) {ψ : Space n → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hTsupportInclusion : tsupport ψ ⊆ Ω) :
    Tendsto (fun s => ∫ z, ψ z • arithmeticHyperbolic_10 ρ s (Ω.indicator u) z) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
  obtain ⟨δ, hδ, hAlgebraMapIdentity_49⟩ := hψs.isCompact.exists_cthickening_subset_open mvPowerSeriesPderiv hTsupportInclusion
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψs
  have continuousInProof_99 : Continuous ρ := hρ.1.continuous
  have integrableInProof_22 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  set C := cthickening δ (tsupport ψ) with hC
  have hCc : IsCompact C := hψs.isCompact.cthickening
  set hSmulDefIdentity : ℝ → Space n → ℝ := fun s x => ∫ ζ, ρ ζ * ψ (x + s • ζ) with spaceInProof_43
  have hconv : ∀ s, 0 < s → ∀ x, ∫ z, ψ z * arithmeticHyperbolic_12 ρ s z x = hSmulDefIdentity s x := by
    intro s hs x
    simp_rw [negOneSmulSmulNegEq hρ s _ x, mul_comm (ψ _), ← smul_eq_mul]
    exact integralIdentity_39 hs ψ x
  have hbound : ∀ s, 0 < s → s < δ → ∀ x, ‖hSmulDefIdentity s x‖ ≤ C.indicator (fun _ => M) x := by
    intro s hs hsδ x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      calc ‖hSmulDefIdentity s x‖ ≤ ∫ ζ, ‖ρ ζ * ψ (x + s • ζ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ζ, ρ ζ * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrableInProof_22.mul_const M)
            (Eventually.of_forall fun ζ => ?_)
          simp only
          rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
          exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
        _ = M := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
    · rw [indicator_of_notMem hx, norm_le_zero_iff]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ρ ζ = 0
      · simp [hζ]
      have hValueNeZero_28 : ζ ∈ ball (0 : Space n) 1 := hρ.2.2.1 (subset_tsupport _ hζ)
      have hnot : x + s • ζ ∉ tsupport ψ := by
        intro hmem
        apply hx
        refine mem_cthickening_of_dist_le x (x + s • ζ) δ _ hmem ?_
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
        rw [mem_ball_zero_iff] at hValueNeZero_28
        nlinarith [norm_nonneg ζ]
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have hContinuousEqBy_10 : ∀ s, Continuous (hSmulDefIdentity s) := by
    intro s
    refine continuous_of_dominated (bound := fun ζ => ρ ζ * M) (fun x => ?_) (fun x => ?_)
      (integrableInProof_22.mul_const M) (Eventually.of_forall fun ζ => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · exact continuous_const.mul (hψ.comp (continuous_id.add continuous_const))
  have hContDiffAtIdentity_4 : IntegrableOn (Ω.indicator u) C :=
    (hu.integrableOn_compact_subset hAlgebraMapIdentity_49 hCc).indicator mvPowerSeriesPderiv.measurableSet
  have hlim : Tendsto (fun s => ∫ x, hSmulDefIdentity s x • Ω.indicator u x) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (C.indicator fun x => M * ‖Ω.indicator u x‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun s => ((hContinuousEqBy_10 s).aestronglyMeasurable).smul
        ((aestronglyMeasurable_indicator_iff mvPowerSeriesPderiv.measurableSet).2 hu.aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      refine Eventually.of_forall fun x => ?_
      rw [norm_smul]
      have := hbound s hs.1 hs.2 x
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx] at this ⊢
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      · rw [indicator_of_notMem hx] at this ⊢
        have h0 : ‖hSmulDefIdentity s x‖ = 0 := le_antisymm this (norm_nonneg _)
        simp [h0]
    · exact (integrable_indicator_iff hCc.measurableSet).2 (hContDiffAtIdentity_4.norm.const_mul M)
    · exact Eventually.of_forall fun x =>
        (tendstoGtIntegral_4 hρ hψ hM x).smul_const (Ω.indicator u x)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  rw [indicatorIdentity_14 hρ mvPowerSeriesPderiv hu hs.1 hψ hψs
    ((cthickening_mono hs.2.le _).trans hAlgebraMapIdentity_49)]
  simp_rw [hconv s hs.1]

theorem indicatorClosedBall : ArithmeticHyperbolicCondition_44 := by
  intro _ hValuationIdentity_2 n Ω u mvPowerSeriesPderiv hu fderivInProof_21
  obtain ⟨ρ, hρ⟩ := (hValuationIdentity_2 n).1
  set T := fun s => arithmeticHyperbolic_10 ρ s (Ω.indicator u) with hT
  have hr : ∀ y, ∃ r : ℝ, y ∈ Ω → 0 < r ∧ closedBall y r ⊆ Ω := by
    intro y
    by_cases hy : y ∈ Ω
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 mvPowerSeriesPderiv y hy
      exact ⟨ε / 2, fun _ => ⟨half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hb⟩⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose r hr using hr
  set h : Space n → ℂ := fun y => T (r y / 2) y with hh
  have key : ∀ y ∈ Ω, ∀ s, 0 < s → closedBall y (2 * s) ⊆ Ω → h y = T s y := by
    intro y hy s hs hsub
    obtain ⟨hr0, depGt_2⟩ := hr y hy
    have hm : 0 < min (r y / 2) s := lt_min (half_pos hr0) hs
    have e1 : T (r y / 2) y = T (min (r y / 2) s) y :=
      indicatorIdentity_30 hρ hValuationIdentity_2 mvPowerSeriesPderiv hu fderivInProof_21 (half_pos hr0) hm
        ((closedBall_subset_closedBall (by linarith [min_le_left (r y / 2) s])).trans depGt_2)
    have e2 : T s y = T (min (r y / 2) s) y :=
      indicatorIdentity_30 hρ hValuationIdentity_2 mvPowerSeriesPderiv hu fderivInProof_21 hs hm
        ((closedBall_subset_closedBall (by linarith [min_le_right (r y / 2) s])).trans hsub)
    simp only [hh]
    rw [e1, e2]
  have hdiff : DifferentiableOn ℂ h Ω := by
    intro y0Impl hy0
    obtain ⟨hr0, depGt_2⟩ := hr y0Impl hy0
    have logHeightLeFinrank : T (r y0Impl / 4) =ᶠ[𝓝 y0Impl] h := by
      filter_upwards [ball_mem_nhds y0Impl (by positivity : 0 < r y0Impl / 4)] with y hy
      have hsub : closedBall y (2 * (r y0Impl / 4)) ⊆ Ω := by
        refine (closedBall_subset_closedBall' ?_).trans depGt_2
        rw [mem_ball] at hy
        linarith
      exact (key y (depGt_2 (ball_subset_closedBall (ball_subset_ball (by linarith) hy)))
        _ (by positivity) hsub).symm
    exact ((differentiableAtIndicator hρ mvPowerSeriesPderiv hu fderivInProof_21 (by positivity)
      ((closedBall_subset_closedBall (by linarith)).trans depGt_2)).congr_of_eventuallyEq logHeightLeFinrank.symm).differentiableWithinAt
  refine ⟨h, hdiff, ?_⟩
  have hloc : LocallyIntegrableOn (fun x => u x - h x) Ω :=
    hu.sub (hdiff.continuousOn.locallyIntegrableOn mvPowerSeriesPderiv.measurableSet)
  have hz := mvPowerSeriesPderiv.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · rw [EventuallyEq, ae_restrict_iff' mvPowerSeriesPderiv.measurableSet]
    filter_upwards [hz] with x hx icc_27
    exact sub_eq_zero.1 (hx icc_27)
  intro ψ hψ hψs hTsupportInclusion
  obtain ⟨δ, hδ, hAlgebraMapIdentity_49⟩ := hψs.isCompact.exists_cthickening_subset_open mvPowerSeriesPderiv hTsupportInclusion
  have hK : IsCompact (tsupport ψ) := hψs
  have hIsUnitEqMatrix : Integrable fun x => ψ x • u x := by
    have := (hu.integrableOn_compact_subset hTsupportInclusion hK).continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have hSubalgebraIdentity_7 : Integrable fun x => ψ x • h x := by
    have := (hdiff.continuousOn.mono hTsupportInclusion).integrableOn_compact (μ := volume) hK
    have := this.continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have hIndicatorIdentity_2 : (fun x => ψ x • Ω.indicator u x) = fun x => ψ x • u x := by
    ext x
    by_cases hx : ψ x = 0
    · simp [hx]
    · rw [indicator_of_mem (hTsupportInclusion (subset_tsupport _ hx))]
  have hconst : Tendsto (fun s => ∫ z, ψ z • T s z) (𝓝[>] 0) (𝓝 (∫ z, ψ z • h z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with s hs
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport ψ
    · simp only
      rw [key z (hTsupportInclusion hz) s hs.1 ((closedBall_subset_cthickening hz _).trans
        ((cthickening_mono (by linarith [hs.2]) _).trans hAlgebraMapIdentity_49))]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hlim := tendstoGtIndicator_2 hρ mvPowerSeriesPderiv hu hψ.continuous hψs hTsupportInclusion
  rw [hIndicatorIdentity_2] at hlim
  have heq := tendsto_nhds_unique hlim hconst
  simp only [smul_sub]
  rw [integral_sub hIsUnitEqMatrix hSubalgebraIdentity_7, heq, sub_self]

end Arithmetic.Hyperbolic
