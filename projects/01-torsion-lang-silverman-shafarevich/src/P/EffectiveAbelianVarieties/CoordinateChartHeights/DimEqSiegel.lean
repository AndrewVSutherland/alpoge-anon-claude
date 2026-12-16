import P.FaltingsHeightBounds.HeightConjectureDefs.FoundationsLemmas3
import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldCondition
import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldDimCondition

namespace ExplicitAbelianVarieties

open Arithmetic.AbelianHeights NumberField IsDedekindDomain

theorem dimEqSiegel (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : AbelianVariety K) (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
    A.dim = g ∧ SiegelImpl Ω ∧ A.ToOverOpensCondition_2 σ Ω ∧ ∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w := by
  obtain ⟨K, _, X, σ, U, t, u, Ω, N, d, x, s, n, k⟩ := keyFiniteEmpty g
  obtain ⟨-, S, good⟩ := grpProper_2 K X
  refine ⟨K, inferInstance, ⟨X.X, X.grp, X.proper, X.integral⟩, σ, Ω, S, d, s, ⟨U, t, u, N, ⟨x.1, x.2, x.3, x.4⟩, n, k⟩,
    fun w hw γ hγ ⟨p, prime, e, above, inertia⟩ m P hm hP => ?_⟩
  exact good w hw ⟨γ.toRingEquiv, fun z hz => hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz => by simpa using inertia z hz⟩ m P
    (by simpa [GaloisIsCommMonObjOfIsProperOfTheory.Dv] using hm) hP

end ExplicitAbelianVarieties
