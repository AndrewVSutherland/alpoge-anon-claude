import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore

namespace DeductionImpl
namespace Core
namespace TendstoIioCondition

open Complex Filter Topology Metric

theorem analyticOrderAtNeTop (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
  have hA : AnalyticOnNhd ℂ F Set.univ := fun w _ => hF.analyticAt w
  have h0 : analyticOrderAt F s₀ ≠ ⊤ := by
    rw [(hF.analyticAt s₀).analyticOrderAt_eq_zero.2 h₀]
    exact ENat.zero_ne_top
  exact hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ s₀)
    (Set.mem_univ z) h0

theorem analyticOrderNatAtEqAnalyticOrder (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (z : ℂ) : ((analyticOrderNatAt F z : ℕ) : ℕ∞) = analyticOrderAt F z := by
  exact Nat.cast_analyticOrderNatAt (analyticOrderAtNeTop F hF s₀ h₀ z)

theorem analyticOrderNatAtPos (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (ρ : ℂ) (hρ : F ρ = 0) : 0 < analyticOrderNatAt F ρ := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have h1 := analyticOrderNatAtEqAnalyticOrder F hF s₀ h₀ ρ
  rw [h, Nat.cast_zero] at h1
  exact ((hF.analyticAt ρ).analyticOrderAt_eq_zero.1 h1.symm) hρ

theorem normIdentity_39 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (c : ℂ) (r : ℝ) : {ρ : ℂ | F ρ = 0 ∧ ‖ρ - c‖ ≤ r}.Finite := by
  have hA : AnalyticOnNhd ℂ F Set.univ := fun w _ => hF.analyticAt w
  have hc := hA.preimage_zero_mem_codiscrete (x := s₀) h₀
  have hclImpl : IsClosed (F ⁻¹' {0}) := by
    simpa using (mem_codiscrete'.mp hc).1
  have hdi : IsDiscrete (F ⁻¹' {0}) := by
    simpa using (mem_codiscrete'.mp hc).2
  have hfin : (closedBall c r ∩ F ⁻¹' {0}).Finite :=
    ((isCompact_closedBall c r).inter_right hclImpl).finite (hdi.mono Set.inter_subset_right)
  refine hfin.subset ?_
  intro ρ hρ
  exact ⟨by simpa [mem_closedBall, dist_eq_norm] using hρ.2, by simpa using hρ.1⟩

theorem countableIdentity (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0) :
    {ρ : ℂ | F ρ = 0}.Countable := by
  have : {ρ : ℂ | F ρ = 0} ⊆ ⋃ n : ℕ, {ρ : ℂ | F ρ = 0 ∧ ‖ρ - 0‖ ≤ (n : ℝ)} := by
    intro ρ hρ
    exact Set.mem_iUnion.2 ⟨⌈‖ρ‖⌉₊, hρ, by simpa using Nat.le_ceil ‖ρ‖⟩
  exact (Set.countable_iUnion fun n : ℕ =>
    (normIdentity_39 F hF s₀ h₀ 0 (n : ℝ)).countable).mono this

end TendstoIioCondition
end Core
end DeductionImpl
