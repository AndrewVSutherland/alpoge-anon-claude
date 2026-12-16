module
public import P.FaltingsHeightBounds.NeronModels.IsSchemeTheoreticallyDominantSpec

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.SubalgebraFunctionFieldCondition

open CategoryTheory AlgebraicGeometry

public theorem haveIIsFractionRing_2 : IsDomainIsFractionRingCondition_4 := by
  intro L R _ _ _ _ _ A 𝒩 z h
  haveI := isAffineHomSpecIdentity 𝒩
  haveI := isSchemeTheoreticallyDominantSpec_2 𝒩 (IsFractionRing.injective R L)
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
  haveI : Nonempty (𝒩.generic ⁻¹ᵁ U) := ⟨⟨_, h.mem_open U.isOpen hz⟩⟩
  rw [presheafStalkEqToOver] at ht
  have h1 : 𝒩.generic.app U s = 0 := by
    apply A.toOver.left.germToFunctionField_injective (𝒩.generic ⁻¹ᵁ U)
    rw [map_zero]
    exact ht
  rw [Scheme.Hom.app_injective 𝒩.generic U (h1.trans (map_zero _).symm), map_zero]

end Arithmetic.AbelianHeights.Neron.SubalgebraFunctionFieldCondition
