module
public import P.FaltingsHeightBounds.NeronModels.StalkAlgebra

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.SubalgebraFunctionFieldCondition

open CategoryTheory AlgebraicGeometry

public theorem keyPresheaf : AbelianVarietySmoothModelCondition_2 := by
  intro L R _ _ _ A 𝒩 z h r
  have key : 𝒩.left.presheaf.germ ⊤ (specIdentityGenericPoint 𝒩) trivial ≫ 𝒩.generic.stalkMap (genericPoint _) =
      𝒩.generic.appTop ≫ A.toOver.left.germToFunctionField ⊤ :=
    Scheme.Hom.germ_stalkMap _ _ _ _
  have e : commRingCatPresheaf 𝒩 z ≫ presheafStalk 𝒩 h = CommRingCat.ofHom (algebraMap R L) ≫
      (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appTop ≫ A.toOver.left.germToFunctionField ⊤ := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop_assoc, ← 𝒩.isPullback.w,
      Scheme.Hom.comp_appTop_assoc, commRingCatPresheaf, presheafStalk, Category.assoc, Category.assoc]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    rw [key]
  exact congrArg (fun f => f.hom r) e

end Arithmetic.AbelianHeights.Neron.SubalgebraFunctionFieldCondition
