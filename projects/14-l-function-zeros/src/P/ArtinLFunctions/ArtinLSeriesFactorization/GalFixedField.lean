module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory.PadicAlgClCondition_2

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

open IntermediateField

noncomputable def galFixedField_2 (H : Subgroup Gal(M/ℚ)) : Gal(M/fixedField H) ≃* H :=
  (fixingSubgroupEquiv (fixedField H)).symm.trans
    (MulEquiv.subgroupCongr (fixingSubgroup_fixedField H))

noncomputable def galFixedField (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) : Gal(M/fixedField H) →* ℂˣ :=
  ψ.comp (galFixedField_2 H).toMonoidHom

theorem intermediateFieldIdentity_26 (H : Subgroup Gal(M/ℚ)) : subgroupGal (fixedField H) M = H := by
  refine Eq.trans ?_ (fixingSubgroup_fixedField H)
  ext σ
  show (∀ x : fixedField H, σ (algebraMap (fixedField H) M x) = algebraMap (fixedField H) M x) ↔
    (∀ x : (fixedField H : Set M), σ • (x : M) = x)
  exact ⟨fun h x => h ⟨x, x.2⟩, fun h x => h ⟨x, x.2⟩⟩

theorem fixedFieldIdentity (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    artinLSeries_3 H ψ = subtypeToMonoidHom (subgroupGal (fixedField H) M) (galInProof_3 (fun g => (galFixedField H ψ g : ℂ))) := by
  have e := intermediateFieldIdentity_26 H
  funext g
  unfold artinLSeries_3 subtypeToMonoidHom
  have hc : Nat.card (subgroupGal (fixedField H) M) = Nat.card H := by rw [e]
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hm : x⁻¹ * g * x ∈ H
  · have hm' : x⁻¹ * g * x ∈ subgroupGal (fixedField H) M := by rw [e]; exact hm
    rw [dif_pos hm, dif_pos hm']
    unfold galInProof_3 galFixedField
    simp only [MonoidHom.comp_apply]
    congr 2
  · have hm' : x⁻¹ * g * x ∉ subgroupGal (fixedField H) M := by rw [e]; exact hm
    rw [dif_neg hm, dif_neg hm']

end ArtinLSeries.GalIsDedekindDomainTheory.PadicAlgClCondition_2
