module
public import P.FaltingsHeightBounds.NeronModels.StalkAlgebra

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.SubalgebraFunctionFieldCondition

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety L} (𝒩 : SmoothModel A R)

theorem presheafStalkEqToOver {z : 𝒩.left} (h : specIdentityGenericPoint 𝒩 ⤳ z) (U : 𝒩.left.Opens) (hz : z ∈ U)
    (s : Γ(𝒩.left, U)) :
    (presheafStalk 𝒩 h).hom (𝒩.left.presheaf.germ U z hz s) =
      A.toOver.left.presheaf.germ (𝒩.generic ⁻¹ᵁ U) (genericPoint _) (h.mem_open U.isOpen hz)
        (𝒩.generic.app U s) := by
  have e : 𝒩.left.presheaf.germ U z hz ≫ presheafStalk 𝒩 h = 𝒩.generic.app U ≫
      A.toOver.left.presheaf.germ (𝒩.generic ⁻¹ᵁ U) (genericPoint _) (h.mem_open U.isOpen hz) := by
    rw [presheafStalk]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    exact Scheme.Hom.germ_stalkMap _ _ _ _
  exact congrArg (fun f => f.hom s) e

theorem isAffineHomSpecIdentity : IsAffineHom 𝒩.generic :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) 𝒩.isPullback.flip
    inferInstance

theorem isSchemeTheoreticallyDominantSpec_2 [IsDomain R] (injectiveAlgebraMap_25 : Function.Injective (algebraMap R L)) :
    IsSchemeTheoreticallyDominant 𝒩.generic := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  haveI : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R L))) := by
    rw [isDominant_iff]
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun p => ?_)
    have hb : Spec.map (CommRingCat.ofHom (algebraMap R L)) (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum R) :=
      PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ injectiveAlgebraMap_25)
    have hmem : (⊥ : PrimeSpectrum R) ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
      ⟨_, hb⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
      (specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le))
  haveI : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
    .of_isDominant _
  exact .of_isPullback 𝒩.isPullback.flip

end Arithmetic.AbelianHeights.Neron.SubalgebraFunctionFieldCondition
