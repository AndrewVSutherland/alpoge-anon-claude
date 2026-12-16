import P.PointedCurveHeights.DiscFormComparison.PolynomialMvPolynomial
import P.PointedCurveHeights.DiscFormComparison.TendstoGtCoeff
import P.PointedCurveHeights.DiscFormComparison.ValueNeZero

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace Arithmetic.MilnorWood.DiscFormComparison.MetricBallTheory.SubalgebraIsIntegralCondition.CoeffOrderTopNeDistZeroLeftTheory

open Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousIsSmoothFormCondition SummableIntIffSummableNatAndNegSumTheory

theorem derivationNeZero_2 {y : ℂ⸨X⸩} (hy : y ∈ subalgebraInProof_44) (hy0 : y ≠ 0) :
    ∃ ε > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → derivationInProof_2 y s ≠ 0 := by
  have hk : ∀ n < y.order, y.coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have hT := DerivZpowDifferentiableAtZpowTheory.tendstoGtCoeff_2 hy y.order hk
  have logHeightLeFinrank := hT.eventually_ne
    (HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hy0).symm)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at logHeightLeFinrank
  obtain ⟨ε, hε, hNeInProof⟩ := logHeightLeFinrank
  refine ⟨ε, hε, fun s hs hPolynomialIdentity_3 h => ?_⟩
  have := hNeInProof (by rwa [dist_zero_right]) hs
  exact this (by rw [show (∑' n : ℤ, y.coeff n * s ^ n) = derivationInProof_2 y s from rfl, h, zero_mul])

theorem yEqZero_22 {y : ℂ⸨X⸩} (hy : y ∈ subalgebraInProof_44) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → derivationInProof_2 y s = 0) : y = 0 := by
  by_contra hy0
  obtain ⟨δ, hδ, hNeInProof⟩ := derivationNeZero_2 hy hy0
  set t : ℝ := min ε δ / 2 with ht
  have ht0Impl : 0 < t := by positivity
  have hLtOfLeOfLtIdentity : t < ε := by have := min_le_left ε δ; linarith
  have hNormLtSum : t < δ := by have := min_le_right ε δ; linarith
  have htsImpl : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0Impl.le]
  have hs0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0Impl.ne'
  exact hNeInProof t hs0 (by rw [htsImpl]; exact hNormLtSum) (h t hs0 (by rw [htsImpl]; exact hLtOfLeOfLtIdentity))

theorem differentiableOnDerivation {y : ℂ⸨X⸩} (hy : y ∈ subalgebraInProof_44) :
    DifferentiableOn ℂ (derivationInProof_2 y) (ball 0 1 \ {0}) := fun _ hs =>
  (DerivZpowDifferentiableAtZpowTheory.hasDerivAtGtCoeff hy hs.2
    (mem_ball_zero_iff.mp hs.1)).differentiableAt.differentiableWithinAt

theorem ballEqCountable {y : ℂ⸨X⸩} (hy : y ∈ subalgebraInProof_44) (hy0 : y ≠ 0) :
    {s ∈ ball (0 : ℂ) 1 \ {0} | derivationInProof_2 y s = 0}.Countable := by
  have hiso := EventuallyIffExistsMemDisjointTheory.valueNeZero_73 one_pos (differentiableOnDerivation hy)
    (derivationNeZero_2 hy hy0)
  have hc := EventuallyIffExistsMemDisjointTheory.ballCountable (r := 1) (S := {t | derivationInProof_2 y t = 0})
    fun s hs => hiso s hs
  refine hc.mono ?_
  intro s hs
  exact ⟨hs.1.1, hs.2⟩

theorem differentiableOnUpdate {y : ℂ⸨X⸩} (hy : y ∈ subalgebraInProof_44)
    (h0 : ∀ n < 0, y.coeff n = 0) :
    DifferentiableOn ℂ (Function.update (derivationInProof_2 y) 0 (y.coeff 0)) (ball 0 1) := by
  have hT : Tendsto (derivationInProof_2 y) (𝓝[≠] 0) (𝓝 (y.coeff 0)) := by
    have := DerivZpowDifferentiableAtZpowTheory.tendstoGtCoeff_2 hy 0 h0
    simp only [neg_zero, zpow_zero, mul_one] at this
    exact this
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ ({0} : Set ℂ) := by
    intro s _
    by_cases hs : s = 0
    · exact ⟨1, one_pos, fun t _ htsImpl => by rw [hs] at htsImpl; exact htsImpl⟩
    · refine ⟨‖s‖, norm_pos_iff.mpr hs, fun t ht _ htzImpl => ?_⟩
      rw [Set.mem_singleton_iff] at htzImpl
      rw [htzImpl, mem_ball, dist_zero_left] at ht
      exact lt_irrefl _ ht
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ {0}, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s → ‖derivationInProof_2 y t‖ ≤ C := by
    rintro s ⟨-, hs⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    have logHeightLeFinrank := hT.norm.eventually (gt_mem_nhds (lt_add_one ‖y.coeff 0‖))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at logHeightLeFinrank
    obtain ⟨ε, hε, hle⟩ := logHeightLeFinrank
    exact ⟨ε, hε, ‖y.coeff 0‖ + 1, fun t ht htsImpl => (hle ht htsImpl).le⟩
  obtain ⟨g, hg, hgf⟩ := EventuallyIffExistsMemDisjointTheory.differentiableOnIdentity_4 hS
    (differentiableOnDerivation hy) hb
  have hg0 : g 0 = y.coeff 0 := by
    have hc : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
      ((hg 0 (mem_ball_self one_pos)).continuousWithinAt.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto.mono_left nhdsWithin_le_nhds
    have heq : derivationInProof_2 y =ᶠ[𝓝[≠] 0] g := by
      filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
        with t ht htzImpl
      exact (hgf t ⟨ht.2, htzImpl⟩).symm
    exact tendsto_nhds_unique hc (hT.congr' heq)
  refine hg.congr fun s hs => ?_
  by_cases hs0 : s = 0
  · subst hs0
    rw [Function.update_self, hg0]
  · rw [Function.update_of_ne hs0]
    exact (hgf s ⟨hs, hs0⟩).symm

end Arithmetic.MilnorWood.DiscFormComparison.MetricBallTheory.SubalgebraIsIntegralCondition.CoeffOrderTopNeDistZeroLeftTheory
