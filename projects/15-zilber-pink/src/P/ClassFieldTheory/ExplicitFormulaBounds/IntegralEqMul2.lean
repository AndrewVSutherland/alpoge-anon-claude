import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.PowIdentity
import P.ClassFieldTheory.ExplicitFormulaBounds.NormBound
import P.ClassFieldTheory.ExplicitFormulaBounds.IntegralEqMul

namespace DeductionImpl
namespace Core
namespace IsCompactContDiffCondition

open Complex Filter Topology MeasureTheory

theorem integralEqZero_4 (x : ℝ) (hx : 2 ≤ x) : ∫ t : ℝ, coreInProof_7 x (2 + t * I) = 0 := by
  have h := integralEqMul_3 x hx 1 one_pos
  simp only [ofReal_one, one_cpow, one_mul] at h
  rw [h]
  simp [coreInProof_35]

theorem integrableGtAdd_2 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    Integrable (fun t : ℝ => coreInProof_7 x (2 + t * I) / (2 + t * I - ρ)) := by
  have hδ : 0 < 2 - ρ.re := by linarith
  have hNeInProof : ∀ t : ℝ, 2 - ρ.re ≤ ‖2 + t * I - ρ‖ := by
    intro t
    have h := Complex.re_le_norm (2 + t * I - ρ)
    simpa using h
  have hne0 : ∀ t : ℝ, 2 + t * I - ρ ≠ 0 := by
    intro t h
    have := hNeInProof t
    rw [h, norm_zero] at this
    linarith
  refine ((integrableGtAdd x hx).norm.div_const (2 - ρ.re)).mono' ?_ ?_
  · simp_rw [div_eq_mul_inv]
    exact (integrableGtAdd x hx).aestronglyMeasurable.mul
      ((Continuous.inv₀ (by fun_prop) hne0).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hNeInProof t)

private lemma addEqSum (ρ : ℂ) (t : ℝ) : (ρ - (2 + t * I) - 1).re = ρ.re - 3 := by
  simp
  ring

private lemma ioiEqAdd_2 (ρ : ℂ) (hρ : ρ.re < 2) (t : ℝ) :
    ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (ρ - (2 + t * I) - 1) = 1 / (2 + t * I - ρ) := by
  rw [integral_Ioi_cpow_of_lt (by rw [addEqSum]; linarith) one_pos]
  rw [show ρ - (2 + t * I) - 1 + 1 = -(2 + t * I - ρ) by ring]
  simp only [ofReal_one, one_cpow]
  rw [neg_div, ← div_neg]
  ring

theorem integralEqMul_2 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    ∫ t : ℝ, coreInProof_7 x (2 + t * I) / (2 + t * I - ρ) = 2 * Real.pi * coreInProof_7 x ρ := by
  have hint : Integrable (Function.uncurry fun (t u : ℝ) =>
      coreInProof_7 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    have hg : Integrable (fun t : ℝ => ‖coreInProof_7 x (2 + t * I)‖) := (integrableGtAdd x hx).norm
    have hh : Integrable (fun u : ℝ => u ^ (ρ.re - 3)) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine (hg.mul_prod hh).mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => coreInProof_7 x (2 + z.1 * I))
          ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) :=
        (integrableGtAdd x hx).aestronglyMeasurable.comp_fst
      have h2 : Measurable (fun z : ℝ × ℝ => (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)) := by
        fun_prop
      exact h1.mul h2.aestronglyMeasurable
    · have hae : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))),
          z.2 ∈ Set.Ioi (1 : ℝ) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with z hz
      have hz0Impl : (0 : ℝ) < z.2 := lt_trans one_pos hz
      show ‖coreInProof_7 x (2 + z.1 * I) * (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)‖ ≤
        ‖coreInProof_7 x (2 + z.1 * I)‖ * z.2 ^ (ρ.re - 3)
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hz0Impl, addEqSum]
  have step1Impl : (∫ t : ℝ, coreInProof_7 x (2 + t * I) / (2 + t * I - ρ)) =
      ∫ t : ℝ, ∫ u in Set.Ioi (1 : ℝ), coreInProof_7 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) := by
    congr 1
    ext t
    rw [integral_const_mul, ioiEqAdd_2 ρ hρ t, mul_one_div]
  have step2Impl : ∀ u ∈ Set.Ioi (1 : ℝ),
      (∫ t : ℝ, coreInProof_7 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1)) =
        2 * Real.pi * ((coreInProof_35 x u : ℂ) * (u : ℂ) ^ (ρ - 1)) := by
    intro u hu
    have hValueEqZero_27 : (0 : ℝ) < u := lt_trans one_pos hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hValueEqZero_27.ne'
    have hfunImpl : ∀ t : ℝ, coreInProof_7 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) =
        (u : ℂ) ^ (ρ - 1) * ((u : ℂ) ^ (-(2 + t * I)) * coreInProof_7 x (2 + t * I)) := by
      intro t
      rw [show ρ - (2 + t * I) - 1 = (ρ - 1) + -(2 + t * I) by ring, cpow_add _ _ hu0]
      ring
    simp_rw [hfunImpl]
    rw [integral_const_mul, integralEqMul_3 x hx u hValueEqZero_27]
    ring
  have hW : ∀ u ∈ Set.Ioi (1 : ℝ) \ Set.Ioc 1 x, (coreInProof_35 x u : ℂ) * (u : ℂ) ^ (ρ - 1) = 0 := by
    intro u ⟨hu1, hu2⟩
    have tendstoAtTop_26 : x < u := by
      by_contra h
      exact hu2 ⟨hu1, not_lt.mp h⟩
    have : coreInProof_35 x u = 0 := by
      unfold coreInProof_35
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp only [Set.mem_Ioi] at hu1; linarith)
    simp [this]
  rw [step1Impl, integral_integral_swap hint, setIntegral_congr_fun measurableSet_Ioi step2Impl,
    integral_const_mul,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self hW,
    coreInProof_7, intervalIntegral.integral_of_le (by linarith)]

end IsCompactContDiffCondition
end Core
end DeductionImpl
