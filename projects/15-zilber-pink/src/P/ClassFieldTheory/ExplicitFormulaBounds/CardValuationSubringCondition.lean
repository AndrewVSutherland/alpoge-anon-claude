import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare

namespace DeductionImpl
namespace Core

open Complex

noncomputable def logLogDeriv (m a b : ℕ) (Q : ℝ) (s : ℂ) : ℂ :=
  (m : ℂ) * (1 / s + 1 / (s - 1)) + (Real.log Q : ℂ) / 2 + (a : ℂ) * logDeriv Gammaℝ s +
    (b : ℂ) * logDeriv Gammaℝ (s + 1)

def DifferentiableExpCondition_3 (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ) : Prop :=
  Differentiable ℂ F ∧
  (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
  (∀ s : ℂ, F s = 0 → s.re = 1 / 2) ∧
  1 ≤ Q ∧
  (∀ n : ℕ, ‖c n‖ ≤ ((a + b : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n) ∧
  ∀ s : ℂ, 1 < s.re → logDeriv F s = logLogDeriv m a b Q s - LSeries c s

def CardValuationSubringCondition (P : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, ‖P (1 - (starRingEnd ℂ) s)‖ = ‖P s‖

end Core
end DeductionImpl
