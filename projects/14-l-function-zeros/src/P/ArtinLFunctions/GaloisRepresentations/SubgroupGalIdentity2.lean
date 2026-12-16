module

public import P.ArtinLFunctions.GaloisRepresentations.SubgroupGal

@[expose] public section

namespace ArtinLSeries.RestrictMapQTheory

variable {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M] [Algebra M₀ M]

theorem subgroupGalEqAlgebraMap (K : IntermediateField ℚ M₀) :
    subgroupGal_2 K M = (K.map (algebraMap M₀ M).toRatAlgHom).fixingSubgroup := by
  ext σ
  change (∀ x ∈ K, σ (algebraMap M₀ M x) = algebraMap M₀ M x) ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩

theorem subgroupGalIdentity_3 (K₁ K₂ : IntermediateField ℚ M₀) :
    subgroupGal_2 (K₁ ⊔ K₂) M = subgroupGal_2 K₁ M ⊓ subgroupGal_2 K₂ M := by
  simp only [subgroupGalEqAlgebraMap, IntermediateField.map_sup,
    IntermediateField.fixingSubgroup_sup]

theorem subgroupGalIdentity_2 [IsGalois ℚ M] (K₁ K₂ : IntermediateField ℚ M₀) :
    subgroupGal_2 (K₁ ⊓ K₂) M = subgroupGal_2 K₁ M ⊔ subgroupGal_2 K₂ M := by
  have hmapImpl : (K₁ ⊓ K₂).map (algebraMap M₀ M).toRatAlgHom =
      K₁.map (algebraMap M₀ M).toRatAlgHom ⊓ K₂.map (algebraMap M₀ M).toRatAlgHom := by
    apply SetLike.coe_injective
    simp only [IntermediateField.coe_map, IntermediateField.coe_inf]
    exact Set.image_inter (algebraMap M₀ M).toRatAlgHom.toRingHom.injective
  rw [subgroupGalEqAlgebraMap, subgroupGalEqAlgebraMap,
    subgroupGalEqAlgebraMap, hmapImpl]
  exact congrArg OrderDual.ofDual
    ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := M)).map_inf _ _)

end ArtinLSeries.RestrictMapQTheory
