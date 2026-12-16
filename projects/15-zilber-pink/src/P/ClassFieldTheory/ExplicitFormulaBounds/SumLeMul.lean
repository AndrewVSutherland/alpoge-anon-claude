import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.PowIdentity
import P.ClassFieldTheory.ExplicitFormulaBounds.LogNonneg
import P.ClassFieldTheory.ExplicitFormulaBounds.NormBound
import P.ClassFieldTheory.ExplicitFormulaBounds.SumLeMul2

namespace DeductionImpl
namespace Core

open Complex

theorem subIdentity_260 (x : ℝ) (n : ℕ) (hn : 2 ≤ n) (hnx : (n : ℝ) ≤ x) : coreInProof_35 x n = x - n := by
  exact IsCompactContDiffCondition.subIdentity_99 x n hn hnx

theorem powIdentity_194 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ -1) :
    coreInProof_7 x s = (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)) /
      (s * (s + 1)) := by
  exact IsCompactContDiffCondition.powIdentity_54 x hx s h₀ h₁

theorem mulIdentity_671 (x : ℝ) (hx : 2 ≤ x) : coreInProof_7 x 1 = ((x - 1) * (x - 2) / 2 : ℝ) := by
  exact IsCompactContDiffCondition.mulIdentity_762 x hx

theorem logIdentity_120 (x : ℝ) (hx : 2 ≤ x) :
    coreInProof_7 x 0 = (x * Real.log x - 2 * (x - 1) * Real.log 2 : ℝ) := by
  exact IsCompactContDiffCondition.logIdentity_50 x hx

theorem normBoundInProof_54 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖coreInProof_7 x ρ‖ ≤ (x ^ (3 / 2 : ℝ) + 4 * x) / ‖ρ * (ρ + 1)‖ := by
  exact IsCompactContDiffCondition.normBoundInProof_57 x hx ρ hρ

theorem sumLeLog_29 (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, coreInProof_7 x (-(2 * (k : ℂ)))‖ ≤ x * Real.log x + 2 * x := by
  exact IsCompactContDiffCondition.sumLeLog_13 x hx

theorem sumLeMul_19 (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, coreInProof_7 x (-(2 * (k : ℂ) + 1))‖ ≤ 2 * x := by
  exact IsCompactContDiffCondition.sumLeMul_12 x hx

end Core
end DeductionImpl
