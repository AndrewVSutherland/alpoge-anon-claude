import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.CardValuationSubringCondition
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.LogDerivEqSub2
import P.ClassFieldTheory.ExplicitFormulaBounds.LogDerivLeLog3
import P.ClassFieldTheory.ExplicitFormulaBounds.LogDerivDistinct
import P.ClassFieldTheory.ExplicitFormulaBounds.SumEqLSeries
import P.ClassFieldTheory.ExplicitFormulaBounds.SumLeLog3

namespace DeductionImpl
namespace Core

open Complex

theorem logDerivDistinct (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : ExpCondition_7 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) :
    ∃ κ : ℝ, ∀ s : ℂ, F s ≠ 0 →
      (logDeriv F s).re = κ + analyticOrderNatAtInProof F (fun ρ => (s.re - 1 / 2) / ‖s - ρ‖ ^ 2) := by
  exact AnalyticOrderNatAtLogDerivTheory.logDerivDistinct F hF hG hz

theorem sumEqLSeries {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, DifferentiableExpCondition_3 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : CardValuationSubringCondition (fun s => ∏ j ∈ S, F j s)) (σ t : ℝ) (hσ : 1 < σ) :
    ∑ j ∈ S, analyticOrderNatAtInProof (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
      ∑ j ∈ S, (logLogDeriv (m j) (a j) (b j) (Q j) ((σ : ℂ) + (t : ℂ) * I) -
        LSeries (c j) ((σ : ℂ) + (t : ℂ) * I)).re := by
  exact AnalyticOrderNatAtLogDerivTheory.sumEqLSeries S F c m a b Q hF hsym σ t hσ

theorem sumLeLog_14 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, DifferentiableExpCondition_3 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : CardValuationSubringCondition (fun s => ∏ j ∈ S, F j s)) (t : ℝ) :
    ∑ j ∈ S, analyticOrderNatAtInProof (F j) (fun ρ => 1 / (1 + (ρ.im - t) ^ 2)) ≤
      ∑ j ∈ S, (Real.log (Q j) + 3 * ((a j + b j + m j : ℕ) : ℝ) * (1 + Real.log (|t| + 2))) := by
  exact AnalyticOrderNatAtLogDerivTheory.sumLeLog_14 S F c m a b Q hF hsym t

end Core
end DeductionImpl
