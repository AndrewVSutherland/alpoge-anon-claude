import P.EffectiveAbelianVarieties.EtaleCoordinates.ExistsToAlgebraMkComplex

namespace ThetaCharacteristics.K

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem algebraicNumbersIdentity_3 {L : Type} [Field L] [Countable L] (f g : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x := by
  exact existsToAlgebraMkComplex f g

theorem aMemRange {Ω : Type} [Field Ω] [IsAlgClosed Ω] (q : ℕ) [ExpChar Ω q] (K : Subfield Ω)
    {x : Ω} (h : ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) → σ x = x) : ∃ n, x ^ q ^ n ∈ K := by
  have := Subfield.expChar K q
  obtain ⟨n, a, ha⟩ := powMemAlgebraMap (k := K) q (a := x) fun σ hσ => h σ fun a ha => hσ ⟨a, ha⟩
  exact ⟨n, ha ▸ a.2⟩

end ThetaCharacteristics.K
