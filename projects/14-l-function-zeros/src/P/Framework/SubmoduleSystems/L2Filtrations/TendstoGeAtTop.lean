module

public import P.Framework.SubmoduleSystems.L2Filtrations.AddIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.StrictMonoGtStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration.IntegralMapAemeasurableTheory
variable {L : Type*} [CompleteRankLattice L]

theorem monotoneId : PrimesPminLogPminData id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem lipschitzWithGtMax_2 (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min (A : ℝ)).const_max (-(A : ℝ))

theorem maxGt_4 (A : ℝ≥0) : PrimesPminLogPminData fun a => max (-A) (min A a) := by
  refine ⟨fun a b h => by gcongr, 1, fun a => ?_⟩
  have := (lipschitzWithGtMax_2 A).dist_le_mul a 0
  simp [A.coe_nonneg] at this
  linarith

theorem maxIdentity_43 (A : ℝ≥0) (a : ℝ) :
    (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have := A.coe_nonneg
  grind [abs_of_nonneg, abs_of_nonpos]

theorem addMemIcc_3 {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h1 := (le_div_iff₀ hδ).1 (Int.floor_le ((a - θ) / δ))
  have h2 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem addGt_91 {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : PrimesPminLogPminData fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have := Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h θ) hδ.le)
    gcongr
  · have h := addMemIcc_3 hδ θ a
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2, le_abs_self a, neg_abs_le a, abs_nonneg a]

theorem distEqIntegral (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (x : L2Filtration L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.rankMeasure := by
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
  have hd : Measurable fun a : ℝ => (a, a) := measurable_id.prodMk measurable_id
  rw [dist_sq_eq_integral_sq_sub, measureIdentity_10, measureIdentity_12, Measure.map_map hm hd,
    integral_map (hm.comp hd).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  rfl

theorem distEqIntegral_5 {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.rankMeasure := by
  simpa [monotoneIdEqX] using distEqIntegral id φ monotoneId h x

theorem lipschitzWithInProof_4 {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : L2Filtration L → L2Filtration L) := by
  refine .of_dist_le_mul fun x y => le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, φ p.2) :=
    (h.mono.measurable.comp measurable_fst).prodMk (h.mono.measurable.comp measurable_snd)
  rw [dist_sq_eq_integral_sq_sub, measureIdentity_10, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), mul_pow, dist_sq_eq_integral_sq_sub, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _)
    (((memLpGtMeasure x y).sub (memLpGtMeasure_2 x y)).integrable_sq.const_mul _) (ae_of_all _ fun p => ?_)
  simpa [Real.dist_eq, mul_pow] using pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2

theorem lipschitzWithGtLam (A : ℝ≥0) : LipschitzWith 1 (truncate A : L2Filtration L → L2Filtration L) := by
  rw [show (truncate A : L2Filtration L → L2Filtration L) = comp _ (maxGt_4 A) from funext (stepIdentityLeMaxLeftEq A _)]
  exact lipschitzWithInProof_4 _ (lipschitzWithGtMax_2 A)

theorem distEqMax (A : ℝ≥0) (x : L2Filtration L) :
    dist x (x.truncate A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.rankMeasure := by
  rw [stepIdentityLeMaxLeftEq A (maxGt_4 A) x, distEqIntegral_5]
  exact integral_congr_ae (ae_of_all _ fun a => maxIdentity_43 A a)

theorem dLeReal {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) :
    d ≤ δ * √(μ.real univ) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) (integrable_const _)
    (hf.mono fun p hp => ?_)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2

theorem distLeMul {δ θ : ℝ} (hδ : 0 < δ) (x : L2Filtration L) :
    dist x (x.discretize δ θ hδ) ≤ δ * √(totalRank L) := by
  rw [inlBoundIdentity hδ (addGt_91 hδ θ), ← rankMeasure_univ x]
  exact dLeReal hδ.le (distEqIntegral_5 _ x) (ae_of_all _ fun a =>
    abs_le.2 ⟨by linarith [(addMemIcc_3 hδ θ a).1], (addMemIcc_3 hδ θ a).2⟩)

theorem distLeMul_4 {x y : L2Filtration L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.shift δ)
    (h₂ : y ≤ x.shift δ) : dist x y ≤ δ * √(totalRank L) := by
  have h : ∀ᵐ p ∂jointRankMeasure x y, p.2 ≤ p.1 + δ :=
    ae_of_ae_map measurable_swap.aemeasurable (measureIdentity_8 x y ▸ addBound_217 h₂)
  rw [← measureIdentity_5 x y]
  exact dLeReal hδ (dist_sq_eq_integral_sq_sub x y) (((addBound_217 h₁).and h).mono fun p hp =>
    abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩)

theorem tendstoGeAtTop (x : L2Filtration L) : Tendsto (fun A : ℝ≥0 => truncate A x) atTop (𝓝 x) := by
  have hsq : Tendsto (fun A : ℝ≥0 => ∫ a, max (|a| - A) 0 ^ 2 ∂x.rankMeasure) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := x.rankMeasure) (l := atTop)
      (F := fun (A : ℝ≥0) (a : ℝ) => max (|a| - A) 0 ^ 2) (f := fun _ => (0 : ℝ))
      (fun a : ℝ => a ^ 2) (.of_forall fun A => (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun A => ae_of_all _ fun a => ?_) (memLpInProof x).integrable_sq
      (ae_of_all _ fun a => ?_)
    · simpa only [integral_zero] using this
    · rw [Real.norm_of_nonneg (by positivity), ← sq_abs a]
      gcongr
      exact max_le (by linarith [A.coe_nonneg]) (abs_nonneg a)
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop |a|.toNNReal).mono fun A hA => ?_)
      simp [Real.toNNReal_le_iff_le_coe.1 hA]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm x, ← distEqMax, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end L2Filtration.IntegralMapAemeasurableTheory
end ArithmeticProofFramework
