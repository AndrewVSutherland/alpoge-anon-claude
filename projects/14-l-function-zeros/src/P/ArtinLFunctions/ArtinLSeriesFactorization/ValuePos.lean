module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.FinrankBoundEqCard
public import P.ArtinLFunctions.ArtinLSeriesFactorization.HyNcard
public import P.ArtinLFunctions.ArtinLSeriesFactorization.IdealGal

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory.GalIsPrimeTheory

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

theorem asIdealIsMaximal (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (idealGal (L := L) v j).Finite := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod Set.finite_univ).subset ?_
  rintro ⟨P, g⟩ ⟨h1, h2, -⟩
  exact ⟨⟨h1, ⟨h2.symm⟩⟩, Set.mem_univ _⟩

theorem subsetInProof [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : (idealGal_3 M v j y).Finite :=
  (asIdealIsMaximal (L := M) v j).subset fun _ hx => hx.1

theorem injectiveAlgebraMap_17 [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    {y : Ideal (𝓞 L) × Gal(L/K)} (hy : y ∈ idealGal (L := L) v j) :
    (idealGal_3 M v j y).Nonempty := by
  obtain ⟨P, h⟩ := y
  obtain ⟨hP, hPv, hh⟩ := hy
  have hinj : Function.Injective (algebraMap (𝓞 L) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 M)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 M) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have hQP' : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = P := hQP
  have comapAlgebraMap_11 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L) (𝓞 M), ← Ideal.comap_comap, hQP', hPv]
  obtain ⟨g, hg, hgzImpl⟩ := finrankBoundEqCard (L := L) v j Q comapAlgebraMap_11 h (by rw [hQP']; exact hh)
  exact ⟨(Q, g), ⟨hQ, comapAlgebraMap_11, hgzImpl⟩, Prod.ext hQP' hg⟩

theorem valuePos_147 [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K))
    (j : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ y ∈ idealGal (L := L) v j, (idealGal_3 M v j y).ncard = c := by
  have hpos : ∀ y ∈ idealGal (L := L) v j, 0 < (idealGal_3 M v j y).ncard := fun y hy =>
    (Set.ncard_pos (subsetInProof v j y)).2 (injectiveAlgebraMap_17 v j hy)
  by_cases hNeInProof : (idealGal (L := L) v j).Nonempty
  swap
  · exact ⟨1, one_pos, fun y hy => (hNeInProof ⟨y, hy⟩).elim⟩
  obtain ⟨y₀, hy₀⟩ := hNeInProof
  refine ⟨(idealGal_3 M v j y₀).ncard, hpos y₀ hy₀, fun y hy => ?_⟩
  have hunder : y₀.1.under (𝓞 K) = y.1.under (𝓞 K) := hy₀.2.1.trans hy.2.1.symm
  have : y₀.1.IsPrime := hy₀.1
  have : y.1.IsPrime := hy.1
  obtain ⟨γ, hγ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) y₀.1 y.1 hunder
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M γ
  have hc := finrankBoundEqNcard (M := M) v j y₀ τ
  have hy' : (finrankBound L τ • y₀.1, finrankBound L τ * y₀.2 * (finrankBound L τ)⁻¹) ∈ idealGal (L := L) v j := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (hc ▸ (hpos y₀ hy₀).ne')
    exact hx.2 ▸ idealGalIdeal hx.1
  rw [hyNcard v j hy hy' hγ, hc]

end ArtinLSeries.GalIsDedekindDomainTheory.GalIsPrimeTheory
