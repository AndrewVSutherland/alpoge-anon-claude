module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.IdealGal2

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory.GalIsPrimeTheory

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

namespace ClosedConditionDimCondition_2

theorem algebraMapIdentity_330 (g : Gal(M/K)) (a : 𝓞 K) :
    g • algebraMap (𝓞 K) (𝓞 M) a = algebraMap (𝓞 K) (𝓞 M) a := by
  apply RingOfIntegers.ext
  change g (algebraMap K M (a : K)) = algebraMap K M (a : K)
  exact g.commutes _

def idealGal_6 (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) : Ideal (𝓞 M) × Gal(M/K) :=
  (τ • x.1, τ * x.2 * τ⁻¹)

theorem idealGalEqX_2 (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) :
    idealGal_6 τ⁻¹ (idealGal_6 τ x) = x := by
  refine Prod.ext (inv_smul_smul τ x.1) ?_
  change τ⁻¹ * (τ * x.2 * τ⁻¹) * τ⁻¹⁻¹ = x.2
  group

theorem idealGalEqX (τ : Gal(M/K)) (x : Ideal (𝓞 M) × Gal(M/K)) :
    idealGal_6 τ (idealGal_6 τ⁻¹ x) = x := by
  refine Prod.ext (smul_inv_smul τ x.1) ?_
  change τ * (τ⁻¹ * x.2 * τ⁻¹⁻¹) * τ⁻¹ = x.2
  group

def idealGal_2 (τ : Gal(M/K)) : Ideal (𝓞 M) × Gal(M/K) ≃ Ideal (𝓞 M) × Gal(M/K) where
  toFun := idealGal_6 τ
  invFun := idealGal_6 τ⁻¹
  left_inv := idealGalEqX_2 τ
  right_inv := idealGalEqX τ

theorem idealGalMemFinrankBound [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {y : Ideal (𝓞 L) × Gal(L/K)} (τ : Gal(M/K)) {x : Ideal (𝓞 M) × Gal(M/K)}
    (hx : x ∈ idealGal_3 M v j y) :
    idealGal_6 τ x ∈ idealGal_3 M v j (finrankBound L τ • y.1, finrankBound L τ * y.2 * (finrankBound L τ)⁻¹) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
  subst h4
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change (τ • x.1).IsPrime
    exact (Ideal.IsPrime.smul_iff τ).2 h1
  · ext a
    change algebraMap (𝓞 K) (𝓞 M) a ∈ τ • x.1 ↔ a ∈ v.asIdeal
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, algebraMapIdentity_330, ← h2, Ideal.mem_comap]
  · intro z
    change (τ * x.2 * τ⁻¹) • z - z ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ τ • x.1
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', ← mul_smul]
    have hg : τ⁻¹ * (τ * x.2 * τ⁻¹) = x.2 * τ⁻¹ := by group
    rw [hg, mul_smul]
    exact h3 _
  · change (Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) (τ • x.1), finrankBound L (τ * x.2 * τ⁻¹)) =
      (finrankBound L τ • Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) x.1, finrankBound L τ * finrankBound L x.2 * (finrankBound L τ)⁻¹)
    refine Prod.ext ?_ ?_
    · ext b
      change algebraMap (𝓞 L) (𝓞 M) b ∈ τ • x.1 ↔ b ∈ finrankBound L τ • Ideal.comap (algebraMap (𝓞 L) (𝓞 M)) x.1
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        Ideal.mem_comap, ← map_inv, algebraMapIdentity_99]
    · change finrankBound L (τ * x.2 * τ⁻¹) = finrankBound L τ * finrankBound L x.2 * (finrankBound L τ)⁻¹
      rw [map_mul, map_mul, map_inv]

end ClosedConditionDimCondition_2

open ClosedConditionDimCondition_2 in
theorem finrankBoundEqNcard [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) (τ : Gal(M/K)) :
    (idealGal_3 M v j (finrankBound L τ • y.1, finrankBound L τ * y.2 * (finrankBound L τ)⁻¹)).ncard =
      (idealGal_3 M v j y).ncard := by
  have hS : idealGal_3 M v j y =
      idealGal_2 τ ⁻¹' idealGal_3 M v j (finrankBound L τ • y.1, finrankBound L τ * y.2 * (finrankBound L τ)⁻¹) := by
    ext x
    constructor
    · intro hx
      exact idealGalMemFinrankBound τ hx
    · intro hx
      have hx' : idealGal_6 τ x ∈ idealGal_3 M v j (finrankBound L τ • y.1, finrankBound L τ * y.2 * (finrankBound L τ)⁻¹) := hx
      have h := idealGalMemFinrankBound τ⁻¹ hx'
      have hy : ((finrankBound L τ⁻¹ • (finrankBound L τ • y.1, finrankBound L τ * y.2 * (finrankBound L τ)⁻¹).1,
          finrankBound L τ⁻¹ * (finrankBound L τ • y.1, finrankBound L τ * y.2 * (finrankBound L τ)⁻¹).2 * (finrankBound L τ⁻¹)⁻¹) :
            Ideal (𝓞 L) × Gal(L/K)) = y := by
        rw [map_inv]
        refine Prod.ext (inv_smul_smul (finrankBound L τ) y.1) ?_
        change (finrankBound L τ)⁻¹ * (finrankBound L τ * y.2 * (finrankBound L τ)⁻¹) * (finrankBound L τ)⁻¹⁻¹ = y.2
        group
      rw [idealGalEqX_2, hy] at h
      exact h
  rw [hS, Set.ncard_preimage_of_injective_subset_range (idealGal_2 τ).injective
    (by rw [Equiv.range_eq_univ]; exact Set.subset_univ _)]

end ArtinLSeries.GalIsDedekindDomainTheory.GalIsPrimeTheory
