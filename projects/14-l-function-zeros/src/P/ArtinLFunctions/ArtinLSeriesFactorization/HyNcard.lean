module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.FinrankBoundEqI
public import P.ArtinLFunctions.ArtinLSeriesFactorization.PowIffInertia

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory.GalIsPrimeTheory

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem hyNcard [IsGalois K L] [IsGalois K M]
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) {y y' : Ideal (𝓞 L) × Gal(L/K)}
    (hy : y ∈ idealGal (L := L) v j) (hy' : y' ∈ idealGal (L := L) v j) (h1 : y.1 = y'.1) :
    (idealGal_3 M v j y).ncard = (idealGal_3 M v j y').ncard := by
  classical
  obtain ⟨hP, -, houseInProof_7⟩ := hy
  obtain ⟨-, -, hHy_10⟩ := hy'
  set i : Gal(L/K) := y.2⁻¹ * y'.2 with galInProof_13
  have hi : i ∈ y.1.inertia Gal(L/K) := by
    haveI := hP
    exact (powIffInertia houseInProof_7).1 (by rw [h1]; exact hHy_10)
  let ℓ : Ideal (𝓞 M) → Gal(M/K) := fun Q =>
    if hQ : Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 then
      haveI := hQ.1
      Classical.choose (finrankBoundEqI Q i (by rw [hQ.2]; exact hi))
    else 1
  have hℓ : ∀ Q : Ideal (𝓞 M), Q.IsPrime → Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 →
      ℓ Q ∈ Q.inertia Gal(M/K) ∧ finrankBound L (ℓ Q) = i := by
    intro Q hQp hQc
    have hQ : Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := ⟨hQp, hQc⟩
    simp only [ℓ, dif_pos hQ]
    haveI := hQp
    exact Classical.choose_spec (finrankBoundEqI Q i (by rw [hQ.2]; exact hi))
  apply Set.ncard_congr (fun x _ => (x.1, x.2 * ℓ x.1))
  · rintro ⟨Q, g⟩ ⟨⟨hQp, comapAlgebraMap_11, hg⟩, hres⟩
    have hQc : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := congrArg Prod.fst hres
    have hgr : finrankBound L g = y.2 := congrArg Prod.snd hres
    obtain ⟨hinImpl, hri⟩ := hℓ Q hQp hQc
    haveI := hQp
    refine ⟨⟨hQp, comapAlgebraMap_11, ?_⟩, ?_⟩
    · exact (powIffInertia hg).2 (by rwa [inv_mul_cancel_left])
    · refine Prod.ext ?_ ?_
      · exact hQc.trans h1
      · change finrankBound L (g * ℓ Q) = y'.2
        rw [map_mul, hgr, hri, galInProof_13, mul_inv_cancel_left]
  · rintro ⟨Q, g⟩ ⟨Q', g'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [Prod.mk.injEq, true_and]
    exact mul_right_cancel h2
  · rintro ⟨Q, g'⟩ ⟨⟨hQp, comapAlgebraMap_11, hg'⟩, hres⟩
    have hQc : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := (congrArg Prod.fst hres).trans h1.symm
    have hgr : finrankBound L g' = y'.2 := congrArg Prod.snd hres
    obtain ⟨hinImpl, hri⟩ := hℓ Q hQp hQc
    haveI := hQp
    refine ⟨(Q, g' * (ℓ Q)⁻¹), ⟨⟨hQp, comapAlgebraMap_11, ?_⟩, ?_⟩, ?_⟩
    · exact (powIffInertia hg').2 (by rw [inv_mul_cancel_left]; exact inv_mem hinImpl)
    · refine Prod.ext ?_ ?_
      · exact hQc
      · change finrankBound L (g' * (ℓ Q)⁻¹) = y.2
        rw [map_mul, map_inv, hgr, hri, galInProof_13]
        group
    · change (Q, g' * (ℓ Q)⁻¹ * ℓ Q) = (Q, g')
      rw [inv_mul_cancel_right]

end ArtinLSeries.GalIsDedekindDomainTheory.GalIsPrimeTheory
