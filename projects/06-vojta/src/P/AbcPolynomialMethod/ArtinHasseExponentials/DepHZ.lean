import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeNeZeroCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison

theorem depHZ (h₁ : PrimeNeZeroCondition_80) (h₂ : PrimeNeZeroCondition_73) : PrimeNeZeroCondition_58 := by
  intro p _ _ W n ζ ξ κ σ l ι A A' _ _ _ _ _ _ dep Z w Z' w' x hc hZImpl hw hZ' hw'
  obtain ⟨E, hE, e₁⟩ := h₁ p W n ζ ξ κ l dep Z w σ x hc hZImpl hw
  obtain ⟨E', hEImpl, e₂⟩ := h₁ p W n ζ ξ κ l dep Z' w' σ x hc hZ' hw'
  rw [e₁, e₂]
  exact h₂ p W n ζ ξ κ l dep E E' σ x hc hE hEImpl

end Arithmetic.AllDegreesForm.MixedDepthWittComparison
