import P.PointedCurveHeights.FamilyHeightBounds.DiscsOfWeil

namespace Arithmetic.SmoothCurve
open Module NumberField

def SharpMordellExplicit (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → IsHeightOfPsi γ n discHeight ∧
  ∀ (r s : ℕ) (ε : ℝ), r ≤ s → γ + n ≤ s + 1 → 1 ≤ ε * (s + 1) → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus = γ → P.degree = n - 1 → discHeight F P ≤ (1 + ε) * P.conductor + G s

theorem degGen {G : ℕ → ℕ} (metricStrictBound : DiscMordell G) : SharpMordellExplicit G := by
  refine fun γ n hn hyp => ⟨discIsPsi γ n hn hyp, fun r s ε hr hs hε F _ _ deg P gen e => ?_⟩
  have h₁ := degAll complete weilOfDiscs metricStrictBound s F P (deg.trans hr) (by omega) (by omega)
  have h₂ : 1 / ((s : ℝ) + 1) ≤ ε := by rwa [div_le_iff₀ (by positivity)]
  nlinarith [P.conductorNonneg]

end Arithmetic.SmoothCurve
