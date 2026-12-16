module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory.PadicAlgClCondition_2

open NumberField IsDedekindDomain
open scoped Pointwise

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem primeDiscrIdentity (c τ : Gal(M/ℚ)) (p : ℕ) :
    ZeroFreeHalfPlane.frobeniusWeight M (τ * c * τ⁻¹) p = ZeroFreeHalfPlane.frobeniusWeight M c p := by
  unfold ZeroFreeHalfPlane.frobeniusWeight
  split_ifs with h
  · congr 1
    refine congrArg Nat.cast (Nat.card_congr ?_)
    exact
      { toFun := fun P => ⟨τ⁻¹ • P.1,
          by obtain ⟨h1, h2⟩ := P.2.1; exact ⟨inferInstance, inferInstance⟩, by
            have hc := P.2.2.conj τ⁻¹
            have e : τ⁻¹ * (τ * c * τ⁻¹) * τ⁻¹⁻¹ = c := by group
            rw [e] at hc
            exact hc⟩
        invFun := fun P => ⟨τ • P.1,
          by obtain ⟨h1, h2⟩ := P.2.1; exact ⟨inferInstance, inferInstance⟩,
          P.2.2.conj τ⟩
        left_inv := fun P => Subtype.ext (smul_inv_smul τ P.1)
        right_inv := fun P => Subtype.ext (inv_smul_smul τ P.1) }
  · rfl

end ArtinLSeries.GalIsDedekindDomainTheory.PadicAlgClCondition_2
