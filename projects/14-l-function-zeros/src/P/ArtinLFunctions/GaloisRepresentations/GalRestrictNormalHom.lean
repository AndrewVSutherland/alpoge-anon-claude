module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr

@[expose] public section

namespace ArtinLSeries

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

variable (M) in
def galInProof_5 (ρ : Representation ℂ Gal(L/K) V) : Gal(M/ℚ) → ℂ :=
  subtypeToMonoidHom (subgroupGal K M) (galInProof_3 fun g : Gal(M/K) => isCyclotomicExtensionGalEquivZMod ρ (AlgEquiv.restrictNormalHom L g))

end

end ArtinLSeries
