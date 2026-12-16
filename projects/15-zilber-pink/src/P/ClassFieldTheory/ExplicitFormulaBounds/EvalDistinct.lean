import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.CountableIdentity

namespace DeductionImpl
namespace Core
namespace TendstoIioCondition

open Complex Filter Topology Metric

private theorem differentiableNeZero (G : ℂ → ℂ) (hG : Differentiable ℂ G) (ρ : ℂ) (n : ℕ)
    (hn : analyticOrderAt G ρ = n) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ (∀ z, G z = (z - ρ) ^ n * q z) ∧ q ρ ≠ 0 := by
  classical
  obtain ⟨g₀, hAnalyticAtAnalyticOrderAtEqNatCast, hDifferentiable, logHeightLeFinrank⟩ := ((hG.analyticAt ρ).analyticOrderAt_eq_natCast).1 hn
  let q : ℂ → ℂ := fun z => if z = ρ then g₀ ρ else G z / (z - ρ) ^ n
  have hNormIdentity_4 : q ρ = g₀ ρ := by simp [q]
  have hPolynomialDistinct_2 : ∀ z, z ≠ ρ → q z = G z / (z - ρ) ^ n := fun z hz => by simp [q, hz]
  have heq : q =ᶠ[𝓝 ρ] g₀ := by
    filter_upwards [logHeightLeFinrank] with z hz
    by_cases h : z = ρ
    · rw [h]; exact hNormIdentity_4
    · rw [hPolynomialDistinct_2 z h, hz, smul_eq_mul]
      have : (z - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
      field_simp
  refine ⟨q, ?_, ?_, ?_⟩
  · intro z
    by_cases h : z = ρ
    · rw [h]
      exact (heq.differentiableAt_iff).2 hAnalyticAtAnalyticOrderAtEqNatCast.differentiableAt
    · have hClosedBallIdentity : q =ᶠ[𝓝 z] fun w => G w / (w - ρ) ^ n := by
        filter_upwards [isOpen_ne.mem_nhds h] with w hw
        exact hPolynomialDistinct_2 w hw
      rw [hClosedBallIdentity.differentiableAt_iff]
      exact (hG z).div ((differentiableAt_id.sub_const ρ).pow n)
        (pow_ne_zero _ (sub_ne_zero.mpr h))
  · intro z
    by_cases h : z = ρ
    · rw [h, hNormIdentity_4]
      have := logHeightLeFinrank.self_of_nhds
      rw [smul_eq_mul] at this
      exact this
    · rw [hPolynomialDistinct_2 z h]
      have : (z - ρ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
      field_simp
  · rw [hNormIdentity_4]; exact hDifferentiable

theorem evalDistinct_4 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (Z : Finset ℂ) (hZImpl : ∀ ρ ∈ Z, F ρ = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, F s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g s) ∧
      ∀ s : ℂ, g s = 0 → F s = 0 ∧ s ∉ Z := by
  classical
  have key : ∀ Z : Finset ℂ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, F s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g s) ∧
      ∀ s : ℂ, g s = 0 → F s = 0 ∧ s ∉ Z := by
    intro Z
    induction Z using Finset.induction_on with
    | empty => exact ⟨F, hF, fun s => by simp, fun s hs => ⟨hs, by simp⟩⟩
    | insert σ Z hσ ih =>
      obtain ⟨g, hg, hFg, hg0⟩ := ih
      have hNatDegreeLeN : Differentiable ℂ (fun s => ∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) := by
        fun_prop
      have subringInProof_502 : (∏ ρ ∈ Z, (σ - ρ) ^ analyticOrderNatAt F ρ) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro ρ hρ
        exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => hσ (h ▸ hρ)))
      have hFeqImpl : F = (fun s => ∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt F ρ) * g :=
        funext fun s => hFg s
      have hordImpl : analyticOrderAt g σ = (analyticOrderNatAt F σ : ℕ∞) := by
        rw [analyticOrderNatAtEqAnalyticOrder F hF s₀ h₀ σ]
        conv_rhs => rw [hFeqImpl]
        rw [analyticOrderAt_mul (hNatDegreeLeN.analyticAt σ) (hg.analyticAt σ),
          ((hNatDegreeLeN.analyticAt σ).analyticOrderAt_eq_zero).2 subringInProof_502, zero_add]
      obtain ⟨q, hq, hgq, hConnectedComponentIn_5⟩ := differentiableNeZero g hg σ _ hordImpl
      refine ⟨q, hq, fun s => ?_, fun s hs => ?_⟩
      · rw [Finset.prod_insert hσ, hFg s, hgq s]; ring
      · have hgs : g s = 0 := by rw [hgq s, hs, mul_zero]
        obtain ⟨h1, h2⟩ := hg0 s hgs
        refine ⟨h1, ?_⟩
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hConnectedComponentIn_5 (h ▸ hs), h2⟩
  exact key Z

end TendstoIioCondition
end Core
end DeductionImpl
