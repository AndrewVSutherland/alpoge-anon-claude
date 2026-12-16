module
public import P.FaltingsHeightBounds.HeightBaseChange.SectionsAlgebra

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open CategoryTheory AlgebraicGeometry Limits TensorProduct

private lemma fromSpecEqSpec {F : Type} [Field F] (A : AbelianVariety F)
    {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    hW.fromSpec ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom
      (@algebraMap F Γ(A.toOver.left, W) _ _ (A.sectionsAlgebra W))) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec A.toOver.hom (isAffineOpen_top _) hW le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

theorem toAlgebraSectionsAlgebra : AbelianVarietyToOverCondition_6 := by
  intro F _ A σ W hW hWa
  let := σ.toAlgebra
  let := A.sectionsAlgebra W
  have hint : IsIntegral (pullback A.toOver.hom (Spec.map (CommRingCat.ofHom σ))) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := A.toOver.hom))
      ℂ _
  let e : Spec (.of (Γ(A.toOver.left, W) ⊗[F] ℂ)) ≅
      pullback hWa.fromSpec (pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom σ))) :=
    (pullbackSpecIso F Γ(A.toOver.left, W) ℂ).symm ≪≫
      pullback.congrHom (fromSpecEqSpec A hWa).symm rfl ≪≫
      (pullbackRightPullbackFstIso _ _ _).symm
  have : IsIntegral (Spec (.of (Γ(A.toOver.left, W) ⊗[F] ℂ))) :=
    isIntegral_of_isOpenImmersion (e.hom ≫ pullback.snd _ _)
  have hd : IsDomain (Γ(A.toOver.left, W) ⊗[F] ℂ) := (affine_isIntegral_iff _).mp this
  exact (Algebra.TensorProduct.comm F ℂ Γ(A.toOver.left, W)).toMulEquiv.isDomain _

end Arithmetic.AbelianHeights
