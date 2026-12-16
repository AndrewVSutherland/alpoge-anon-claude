module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr
public import P.ArtinLFunctions.ArtinLSeriesFactorization.HeightOneSpectrumEqAsIdeal
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ExistsGalIsArithFrobAt
public import P.ArtinLFunctions.ArtinLSeriesFactorization.PowIff

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory.PadicAlgClCondition_2

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem galIdentity_3 (φ : Gal(M/ℚ) → ℂ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hvImpl : ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M) (j : ℕ) (hj : 1 ≤ j) :
    ∑ c : Gal(M/ℚ), (ZeroFreeHalfPlane.frobeniusWeight M c (Ideal.absNorm v.asIdeal) : ℂ) * φ (c ^ j) =
      idealGalNcard (K := ℚ) φ v j := by
  classical
  have hp : (Ideal.absNorm v.asIdeal).Prime := idealAbsNorm_8 v
  have hcard : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  set p := Ideal.absNorm v.asIdeal with hSpanIdentity
  set S : Set (Ideal (𝓞 M)) := (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) with hSdef
  have hS : S.Finite := HermiteCondition.idealSpan_7 hp
  have hex : ∀ Q : Ideal (𝓞 M), ∃ σ : Gal(M/ℚ), Q ∈ S → IsArithFrobAt ℤ σ Q := fun Q => by
    by_cases hQ : Q ∈ S
    · obtain ⟨σ, hσ⟩ := HermiteCondition.existsGalIsArithFrobAt hp hQ
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h => absurd h hQ⟩
  choose fr hfr using hex
  have hGalIff : ∀ Q ∈ S, ∀ c : Gal(M/ℚ), IsArithFrobAt ℤ c Q ↔ c = fr Q := by
    intro Q hQ c
    have h1 := ExpandCondition.powIff_21 hp hvImpl hQ (hfr Q hQ) 1 c
    rw [pow_one, pow_one] at h1
    rw [← h1]
    simp only [AlgHom.IsArithFrobAt, MulSemiringAction.toAlgHom_apply, HermiteCondition.cardEqP_2 hp hQ]
  have hinj : Function.Injective (fun Q : Ideal (𝓞 M) => (Q, fr Q ^ j)) :=
    fun _ _ h => congrArg Prod.fst h
  have hF : idealGal (L := M) v j = (fun Q : Ideal (𝓞 M) => (Q, fr Q ^ j)) '' S := by
    ext ⟨Q, g⟩
    simp only [idealGal, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    rw [hcard]
    constructor
    · rintro ⟨hQp, comapAlgebraMap_11, hg⟩
      have hQ : Q ∈ S := (HermiteCondition.isPrimeIffIdeal v Q).1 ⟨hQp, comapAlgebraMap_11⟩
      exact ⟨Q, hQ, rfl, ((ExpandCondition.powIff_21 hp hvImpl hQ (hfr Q hQ) j g).1 hg).symm⟩
    · rintro ⟨Q', hQ', rfl, rfl⟩
      obtain ⟨hQp, comapAlgebraMap_11⟩ := (HermiteCondition.isPrimeIffIdeal v Q').2 hQ'
      exact ⟨hQp, comapAlgebraMap_11, (ExpandCondition.powIff_21 hp hvImpl hQ' (hfr Q' hQ') j _).2 rfl⟩
  have hSmoothHypersurfacesEqIdx : ∀ c : Gal(M/ℚ), (ZeroFreeHalfPlane.frobeniusWeight M c p : ℂ) =
      ((hS.toFinset.filter (fun Q => fr Q = c)).card : ℂ) / (hS.toFinset.card : ℂ) := by
    intro c
    have e1 : Nat.card {P : Ideal (𝓞 M) // P ∈ S ∧ IsArithFrobAt ℤ c P} =
        (hS.toFinset.filter (fun Q => fr Q = c)).card := by
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun P => by
        simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => ⟨h.1, ((hGalIff P h.1 c).1 h.2).symm⟩,
          fun h => ⟨h.1, (hGalIff P h.1 c).2 h.2.symm⟩⟩)
    have e2 : Nat.card {P : Ideal (𝓞 M) // P ∈ S} = hS.toFinset.card := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hS]
    rw [ZeroFreeHalfPlane.frobeniusWeight, ite_eq_left ⟨hp, hvImpl⟩, e1, e2]
    push_cast
    rfl
  have hSLeUniv : ∑ Q ∈ hS.toFinset, φ (fr Q ^ j) =
      ∑ c : Gal(M/ℚ), ((hS.toFinset.filter (fun Q => fr Q = c)).card : ℂ) * φ (c ^ j) := by
    rw [← Finset.sum_fiberwise hS.toFinset fr (fun Q => φ (fr Q ^ j))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (fun Q hQ => by rw [(Finset.mem_filter.1 hQ).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [idealGalNcard, hF, finsum_mem_image hinj.injOn, Set.ncard_image_of_injective S hinj,
    finsum_mem_eq_finite_toFinset_sum _ hS, Set.ncard_eq_toFinset_card S hS, hSLeUniv, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hSmoothHypersurfacesEqIdx c]
  ring

end ArtinLSeries.GalIsDedekindDomainTheory.PadicAlgClCondition_2
