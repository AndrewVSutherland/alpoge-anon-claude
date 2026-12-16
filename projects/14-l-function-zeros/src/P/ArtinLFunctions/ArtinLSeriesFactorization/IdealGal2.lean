module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory.GalIsPrimeTheory

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

variable (L) in
abbrev finrankBound [IsGalois K L] : Gal(M/K) →* Gal(L/K) :=
  AlgEquiv.restrictNormalHom L

theorem algebraMapIdentity_99 [IsGalois K L] (g : Gal(M/K)) (y : 𝓞 L) :
    algebraMap (𝓞 L) (𝓞 M) (finrankBound L g • y) = g • algebraMap (𝓞 L) (𝓞 M) y := by
  apply RingOfIntegers.ext
  change algebraMap L M ((finrankBound L g) (y : L)) = g (algebraMap L M (y : L))
  exact AlgEquiv.restrictNormal_commutes g L (y : L)

variable (L) in
def idealGal_4 [IsGalois K L] (x : Ideal (𝓞 M) × Gal(M/K)) : Ideal (𝓞 L) × Gal(L/K) :=
  (x.1.comap (algebraMap (𝓞 L) (𝓞 M)), finrankBound L x.2)

variable (M) in
def idealGal_3 [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : Set (Ideal (𝓞 M) × Gal(M/K)) :=
  {x | x ∈ idealGal (L := M) v j ∧ idealGal_4 L x = y}

theorem idealGalIdeal [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 M) × Gal(M/K)} (hx : x ∈ idealGal (L := M) v j) :
    idealGal_4 L x ∈ idealGal (L := L) v j := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, fun y => ?_⟩
  · rw [idealGal_4, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, h2]
  · rw [idealGal_4, Ideal.mem_comap, map_sub, map_pow, algebraMapIdentity_99]
    exact h3 _

end

end ArtinLSeries.GalIsDedekindDomainTheory.GalIsPrimeTheory
