module
public import P.FaltingsHeightBounds.ThetaAffineCharts.CoordBlowupChartRing

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain

theorem arithmeticAbelianHeights_99 (h₂ : MatrixSiegelCondition_11) (h₃ : TopFormModelCondition)
    (h₄ : TopFormModelCondition_2) (h₅ : MatrixSiegelCondition_58) (h₆ : TopFormModelCondition_4) (h₇ : TopFormModelCondition_3)
    (h₈ : ∀ g, @NumberFieldTopFormModelCondition_12 g) (h₉ : ∀ g, @NumberFieldTopFormModelCondition_9 g) : MatrixSiegelCondition_172 := by
  have hnz := h₃ h₂
  have hlc := h₇ (h₄ hnz) (h₆ hnz h₅)
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hlc g
  refine ⟨M₁, hM₁, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  exact h₉ g L _ m (h₈ g L _ m (hA M hM hdvd τ hτ L i y hy F ρ hρ m hm))

theorem dvdDvd (hA : MatrixSiegelCondition_172) (h₁₀ : MatrixSiegelCondition_35)
    (h₁₁ : ∀ g, @NumberFieldTopFormModelCondition_6 g) : MatrixSiegelCondition_57 := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hA g
  obtain ⟨M₂, hM₂, hB⟩ := h₁₀ g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  have hc := hA M hM d₁ τ hτ L i y hy F ρ hρ m hm
  exact ⟨hc, h₁₁ g L _ m hc (hB M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm)⟩

end Arithmetic.AbelianHeights
