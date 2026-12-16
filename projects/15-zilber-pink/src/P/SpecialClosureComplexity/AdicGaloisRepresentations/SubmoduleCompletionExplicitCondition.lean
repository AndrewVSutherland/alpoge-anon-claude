import P.PureShimuraBounds.EffectiveWitnesses.ForAllDataOverCondition
import P.PureShimuraBounds.EffectiveWitnesses.AbsEqNatAbsLeRfl
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries2

set_option autoImplicit false
namespace PureShimuraBounds
open PureShimura
def X.SubmoduleCompletionExplicitCondition_4 (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData) : Prop := ∀ D U₀ R, ComplexityBounds.SubmoduleForAllDataCondition R D U₀ → ValInvImpTheory.SelMinpolyIdentityPrimeTopData S D U₀ (F R)
theorem J.arrGtSubring {F : J.Sc} {S : EvenAevalIdentityValuationData} (b : ComplexityBounds.TopPrimeCondition) (g : submoduleCompletion F) (n : ExplicitInequalitiesImpl F S) (a : X.NumberFieldPrimeCondition F S) (o : X.ForAllDataOverCondition F S) : X.SubmoduleCompletionExplicitCondition_4 F S := fun D U₀ R h => by
  obtain ⟨r₀, l, _, r2, smImpl⟩ := b R D U₀ h
  obtain ⟨-, arrGt, E, ⟨s, -, p, al, -⟩, r, -, q⟩ := h
  have k := n.nm D 3 R s (J.subringInProof_30 s.1)
  exact ⟨⟨arrGt, E, p, al, r, q⟩, J.logHeightLeFinrank_2 (J.dimBound_3 s (J.idLeG g R)), ⟨k.r, k.ζ⟩, a D R s ⟨E, p, al⟩, r₀, l.trans (J.idLeG g R), _, r2, smImpl,
    o D R r₀ s ⟨E, p, al⟩ r2 l⟩
end PureShimuraBounds
