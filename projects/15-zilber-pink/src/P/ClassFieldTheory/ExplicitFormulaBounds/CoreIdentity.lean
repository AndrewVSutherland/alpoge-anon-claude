import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.CardValuationSubringCondition
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.LogDerivEqSub2
import P.ClassFieldTheory.ExplicitFormulaBounds.CountableIdentity

namespace DeductionImpl
namespace VonMangoldtArithmeticFunctionTheory

open Complex

theorem summableGtAnalyticOrderNatAt_3 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Core.ExpCondition_7 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2))) := by
  have h0 : F 0 ≠ 0 := by
    intro h
    have := hz 0 h
    norm_num at this
  have hs := (Core.summableGtAnalyticOrderNatAt F hF hG 0 h0).mul_left 5
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs
  · positivity
  · have hreImpl : (ρ : ℂ).re = 1 / 2 := hz _ ρ.2
    set n : ℝ := ‖(ρ : ℂ)‖ with hn
    set g : ℝ := (ρ : ℂ).im with hg
    have hn0Impl : 0 ≤ n := norm_nonneg _
    have h1 : n ^ 2 = 1 / 4 + g ^ 2 := by
      rw [hn, Complex.sq_norm, Complex.normSq_apply, hreImpl, hg]
      ring
    have h2 : 1 / (1 + g ^ 2) ≤ 5 / (1 + n) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (1 - n), sq_nonneg g]
    have h3 : ((1 + n) ^ 2)⁻¹ ≤ (1 + n) ^ (-(7 / 4 : ℝ)) := by
      have h4 : (1 + n) ^ (-(2 : ℝ)) ≤ (1 + n) ^ (-(7 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rwa [Real.rpow_neg (by linarith), Real.rpow_two] at h4
    have hordImpl : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) := by positivity
    calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + g ^ 2))
        ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (5 * (1 + n) ^ (-(7 / 4 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hordImpl
          calc 1 / (1 + g ^ 2) ≤ 5 / (1 + n) ^ 2 := h2
            _ = 5 * ((1 + n) ^ 2)⁻¹ := by rw [div_eq_mul_inv]
            _ ≤ 5 * (1 + n) ^ (-(7 / 4 : ℝ)) := by gcongr
      _ = 5 * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + n) ^ (-(7 / 4 : ℝ))) := by ring

theorem coreIdentity_10 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Core.ExpCondition_7 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (Y : ℝ) (hY : 1 ≤ Y) :
    Core.analyticOrderNatAtInProof F (fun ρ => ∫ α in (1 : ℝ)..Y, 1 / (α ^ 2 + ρ.im ^ 2)) =
      ∫ α in (1 : ℝ)..Y, Core.analyticOrderNatAtInProof F (fun ρ => 1 / (α ^ 2 + ρ.im ^ 2)) := by
  have h0 : F 0 ≠ 0 := by
    intro h
    have := hz 0 h
    norm_num at this
  have : Countable {ρ : ℂ // F ρ = 0} := (Core.TendstoIioCondition.countableIdentity F hF 0 h0).to_subtype
  have hsum := summableGtAnalyticOrderNatAt_3 F hF hG hz
  have hle : ∀ (ρ : {ρ : ℂ // F ρ = 0}) (t : ℝ), 1 ≤ t →
      ‖(analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (t ^ 2 + (ρ : ℂ).im ^ 2))‖ ≤
        (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2)) := by
    intro ρ t ht
    have hordImpl : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hordImpl
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hmem : ∀ t ∈ Set.uIoc (1 : ℝ) Y, 1 ≤ t := by
    intro t ht
    rw [Set.uIoc_of_le hY] at ht
    exact ht.1.le
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := (1 : ℝ)) (b := Y)
    (F := fun (ρ : {ρ : ℂ // F ρ = 0}) (t : ℝ) =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (t ^ 2 + (ρ : ℂ).im ^ 2)))
    (f := fun t => Core.analyticOrderNatAtInProof F (fun ρ => 1 / (t ^ 2 + ρ.im ^ 2)))
    (fun ρ _ => (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2)))
    (fun ρ => by
      apply Measurable.aestronglyMeasurable
      fun_prop)
    (fun ρ => Filter.Eventually.of_forall (fun t ht => hle ρ t (hmem t ht)))
    (Filter.Eventually.of_forall (fun t _ => hsum))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t ht => by
      have hs : Summable (fun (ρ : {ρ : ℂ // F ρ = 0}) =>
          (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (t ^ 2 + (ρ : ℂ).im ^ 2))) :=
        Summable.of_norm_bounded hsum (fun ρ => hle ρ t (hmem t ht))
      exact hs.hasSum))
  rw [← key.tsum_eq]
  unfold Core.analyticOrderNatAtInProof
  congr 1
  funext ρ
  rw [intervalIntegral.integral_const_mul]

end VonMangoldtArithmeticFunctionTheory
end DeductionImpl
