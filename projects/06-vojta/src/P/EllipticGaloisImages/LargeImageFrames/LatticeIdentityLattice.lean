module
public import P.EllipticGaloisImages.LargeImageFrames.PowIdentity2
public import P.EllipticGaloisImages.LargeImageFrames.IsIntegral
public import P.EllipticGaloisImages.LargeImageFrames.ModularFormCondition

@[expose] public section

namespace Corollaries

theorem latticeIdentityLattice {F : Type} [Field F] (W : WeierstrassCurve F)
    (hj : ¬ IsIntegral ℤ (jInv W)) : PeriodPairLatticeCondition_2 W := by
  intro σ L hL α hα
  by_contra hn
  obtain ⟨τ, μ, hμ, submoduleSpanInProof_52⟩ := latticeIdentity_5 L
  have hα' : ∀ ω ∈ (periodPair_10 τ μ hμ).lattice, α * ω ∈ (periodPair_10 τ μ hμ).lattice := by
    rw [← submoduleSpanInProof_52]
    exact hα
  have hint : IsIntegral ℤ (modularFormDiscriminant τ) :=
    isIntegralInProof_72 hμ (fun n h => hn ⟨n, h⟩) hα'
  have heq : σ (jInv W) = modularFormDiscriminant τ := by
    rw [← powIdentity_238 hL hμ submoduleSpanInProof_52, jInv, map_div₀, map_pow,
      WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  rw [← heq] at hint
  exact hj ((isIntegral_algHom_iff σ.toIntAlgHom σ.injective).1 hint)

end Corollaries
