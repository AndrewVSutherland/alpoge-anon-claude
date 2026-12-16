module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.Cone

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem hconeInProof_2 (P : Cone → ℕ → ℕ → ℕ → Prop)
    (hcone : ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∃ (𝒞 : Cone) (b : ℕ), 𝒞.AddSubmonoidModelCondition g M ∧ P 𝒞 g (g * arithmeticAbelianHeights_2 g - 2) b)
    (hsecImpl : ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → P 𝒞 g e b → 𝒞.PrimeSubfieldCondition_3 g e b) : ConeCondition_3 := by
  intro g hg
  obtain ⟨M₀, hOneBound_23, h⟩ := hcone g hg
  refine ⟨M₀, hOneBound_23, fun M hM hdvd => ?_⟩
  obtain ⟨𝒞, b, hθ, hP⟩ := h M hM hdvd
  exact ⟨𝒞, b, hθ, hsecImpl 𝒞 g _ b (by omega) hP⟩

end Arithmetic.AbelianHeights
