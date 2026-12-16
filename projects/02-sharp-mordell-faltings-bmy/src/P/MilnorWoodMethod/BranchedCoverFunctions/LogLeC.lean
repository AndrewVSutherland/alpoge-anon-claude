import P.MilnorWoodMethod.RemovableSingularities.ExpEqDetIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.MeromorphicAtClosedBallMemNhdsTheory
open Hyperbolic (Space detIdentity)

theorem meromorphicAtInProof_3 {g : ℂ → ℂ} (hg : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g s) {N : ℕ} {c : ℝ}
    (hb : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ N * ‖g s‖ ≤ c) : MeromorphicAt g 0 := by
  refine ⟨N + 1, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_⟩
  · filter_upwards [hg] with s hs
    fun_prop
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have h0 : Tendsto (fun s : ℂ => ‖s‖ * c) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun s : ℂ => ‖s‖ * c := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    simp only [sub_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_smul]
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hb] with s hs
    rw [norm_smul, norm_pow, pow_succ', mul_assoc]
    gcongr

theorem normLeC_11 {g : ℂ → ℂ} (hg : MeromorphicAt g 0) :
    ∀ᶠ N : ℕ in atTop, ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ N * ‖g s‖ ≤ c := by
  obtain ⟨m, hm⟩ := hg
  filter_upwards [eventually_ge_atTop m] with N hN
  refine ⟨‖((0 : ℂ) - 0) ^ m • g 0‖ + 1, eventually_nhdsWithin_of_eventually_nhds ?_⟩
  filter_upwards [hm.continuousAt.norm.eventually (eventually_le_nhds (lt_add_one _)),
    closedBall_mem_nhds (0 : ℂ) one_pos] with s hs h1
  refine le_trans ?_ hs
  rw [sub_zero, norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg s) (mem_closedBall_zero_iff.1 h1) hN)
    (norm_nonneg _)

theorem logLeC_4 {r : ℕ} {g : Fin r → ℂ → ℂ} (hg : ∀ j, MeromorphicAt (g j) 0)
    (hpos : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < sNeMass g s) :
    ∃ (a : ℤ) (c : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), |Real.log (sNeMass g s) - a * Real.log (‖s‖ ^ 2)| ≤ c := by
  have hG : MeromorphicAt (fun s j => g j s) 0 := by
    have : (fun s j => g j s) = fun s => ∑ j, g j s • (Pi.single j 1 : Fin r → ℂ) := by
      funext s k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact MeromorphicAt.fun_sum fun j _ => (hg j).fun_smul (MeromorphicAt.const _ _)
  have hNeInProof : meromorphicOrderAt (fun s j => g j s) 0 ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero hG]
    filter_upwards [hpos] with s hs h
    exact hs.ne' ((detIdentityIff _).2 h)
  obtain ⟨u, hu, hu0, he⟩ := (meromorphicOrderAt_ne_top_iff hG).1 hNeInProof
  have hc : ContinuousAt (fun s => |Real.log (detIdentity (u s))|) 0 :=
    ((continuousDetIdentity.continuousAt.comp hu.continuousAt).log fun h => hu0 ((detIdentityIff _).1 h)).abs
  refine ⟨(meromorphicOrderAt (fun s j => g j s) 0).untop₀, |Real.log (detIdentity (u 0))| + 1, ?_⟩
  filter_upwards [he, hpos, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (hc.eventually (eventually_le_nhds (lt_add_one _)))] with s hs hp h0 hl
  have hs' : sNeMass g s = _ := congrArg detIdentity hs
  rw [normIdentity_3, sub_zero, norm_zpow] at hs'
  have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hu' : detIdentity (u s) ≠ 0 := fun h => hp.ne' (by rw [hs', h, mul_zero])
  rw [hs', Real.log_mul (pow_ne_zero _ (zpow_ne_zero _ hn)) hu', Real.log_pow, Real.log_zpow, Real.log_pow,
    mul_left_comm (_ : ℝ) (Int.cast _), add_sub_cancel_left]
  exact hl

end Arithmetic.MilnorWood.BranchedCoverAnalysis.MeromorphicAtClosedBallMemNhdsTheory
