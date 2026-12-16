module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem asIdealIsMaximal [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (idealGal (L := L) v j).Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).prod
    (Set.finite_univ (α := Gal(L/K)))).subset ?_
  rintro ⟨Q, g⟩ ⟨hQ, hc, -⟩
  exact ⟨⟨hQ, ⟨hc.symm⟩⟩, Set.mem_univ _⟩

variable (L) in
theorem heightOneSpectrumEqAsIdeal_3 (p : HeightOneSpectrum (𝓞 K)) :
    {v : HeightOneSpectrum (𝓞 L) | v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = p.asIdeal}.Finite := by
  refine ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) p.asIdeal).preimage
    (f := HeightOneSpectrum.asIdeal) ?_).subset ?_
  · intro a _ b _ hab
    exact HeightOneSpectrum.ext hab
  · intro v hvImpl
    exact ⟨v.isPrime, ⟨hvImpl.symm⟩⟩

theorem starRingEndMemSubring [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {j : ℕ}
    {x : Ideal (𝓞 L) × Gal(L/K)} (hx : x ∈ idealGal (L := L) v j) (τ : Gal(L/K)) :
    (x.1.comap (MulSemiringAction.toRingHom Gal(L/K) (𝓞 L) τ⁻¹), τ * x.2 * τ⁻¹) ∈
      idealGal (L := L) v j := by
  obtain ⟨hP, hc, hf⟩ := hx
  refine ⟨Ideal.IsPrime.comap _, ?_, ?_⟩
  · rw [Ideal.comap_comap, ← hc]
    congr 1
    ext a
    simp [smul_algebraMap]
  · intro y
    rw [Ideal.mem_comap]
    have := hf (τ⁻¹ • y)
    simpa [smul_sub, smul_pow', mul_smul] using this

section Lift

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

noncomputable def galInProof_6 (h : Gal(M/K)) : Gal(M/ℚ) :=
  AlgEquiv.ofRingEquiv (f := h.toRingEquiv) (fun q => by simp)

theorem galMembership (h : Gal(M/K)) : galInProof_6 h ∈ subgroupGal K M := fun x => h.commutes x

theorem galEqH (h : Gal(M/K)) : galInProof_4 ⟨galInProof_6 h, galMembership h⟩ = h := by
  ext; rfl

theorem galEqG (g : subgroupGal K M) : galInProof_6 (galInProof_4 g) = g := by
  ext; rfl

theorem galIdentity_2 (h : Gal(M/K)) (y : 𝓞 M) : galInProof_6 h • y = h • y :=
  RingOfIntegers.ext rfl

theorem galIdentity_4 (g : subgroupGal K M) (y : 𝓞 M) : galInProof_4 g • y = (g : Gal(M/ℚ)) • y :=
  RingOfIntegers.ext rfl

theorem cardEqFinrank_8 [IsGalois K M] : Nat.card (subgroupGal K M) = Module.finrank K M := by
  rw [← IsGalois.card_aut_eq_finrank]
  refine Nat.card_congr (Equiv.ofBijective galInProof_4 ⟨fun a b hab => ?_, fun h =>
    ⟨⟨galInProof_6 h, galMembership h⟩, galEqH h⟩⟩)
  apply Subtype.ext
  rw [← galEqG a, ← galEqG b, hab]

theorem algebraMapIdentity_166 :
    (algebraMap (𝓞 K) (𝓞 M)).comp (algebraMap (𝓞 ℚ) (𝓞 K)) = algebraMap (𝓞 ℚ) (𝓞 M) := by
  ext a
  change algebraMap K M (algebraMap ℚ K (a : ℚ)) = algebraMap ℚ M (a : ℚ)
  exact DFunLike.congr_fun
    (Subsingleton.elim ((algebraMap K M).comp (algebraMap ℚ K)) (algebraMap ℚ M)) _

end Lift

section Norm

variable {K : Type} [Field K] [NumberField K]

theorem cardEqIdeal_3 (I : Ideal (𝓞 K)) : Nat.card (𝓞 K ⧸ I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem idealBound_3 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

end Norm

end ArtinLSeries.GalIsDedekindDomainTheory.AbsNormApplyCardQuotApplyTheory
