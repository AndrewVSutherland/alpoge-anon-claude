module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GaussValuationResidues.IsNoetherian

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal ENNReal
open CategoryTheory AlgebraicGeometry

private theorem toOverEqSpec_2 {K : Type} [Field K] (A : AbelianVariety K) :
    A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K A.functionField)) := by
  refine ext_of_isAffine ((cancel_mono (Scheme.ΓSpecIso _).hom).1 ?_)
  simp only [Scheme.Hom.comp_appTop, Category.assoc, Scheme.fromSpecStalk_appTop, Scheme.ΓSpecIso_naturality,
    homOfLE_refl, op_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  exact (Iso.hom_inv_id_assoc _ _).symm

public theorem baseFunctionField : TagConditionCondition := by
  intro _ K Ω _ _ A i
  have base : ∀ χ : A.functionField →+* Ω, (Spec.map (CommRingCat.ofHom χ) ≫
      A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (χ.comp (algebraMap K _))) := fun χ => by
    rw [Category.assoc, toOverEqSpec_2, ← Spec.map_comp]
    rfl
  refine ⟨fun χ h => ⟨Additive.ofMul (Over.homMk _ (h ▸ base χ)), rfl, fun Q hQ =>
    Additive.toMul.injective (Over.OverMorphism.ext hQ)⟩, fun P χ h => ⟨?_, fun χ' h' => ?_⟩, fun P hP => ?_,
    fun Ω' _ l i' h => ⟨fun P Q e => ?_, fun P χ hP => ?_⟩⟩
  · exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((base χ).symm.trans
      ((congrArg (· ≫ A.toOver.hom) h).symm.trans (Over.w (Additive.toMul P)))))
  · exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).1 (Eq.trans (Eq.symm h') h)))
  · have e := (SpecToEquivOfLocalRing _ (CommRingCat.of Ω)).symm_apply_apply (Additive.toMul P).left
    generalize hs : SpecToEquivOfLocalRing _ (CommRingCat.of Ω) (Additive.toMul P).left = s at e
    obtain ⟨y, φ, hφ⟩ := s
    obtain rfl : y = genericPoint A.toOver.left :=
      (congrArg Sigma.fst hs).symm.trans (NumberFieldAbelianVarietyCondition_2.yEqGenericPoint fun O hO => hP O hO (Set.mem_univ _))
    exact ⟨φ.hom, e.symm⟩
  · have : Flat (Spec.map (CommRingCat.ofHom l)) := Flat.SpecMap_iff.2 (RingHom.Flat.of_isField (Field.toIsField Ω) _)
    have : Surjective (Spec.map (CommRingCat.ofHom l)) := ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
    have := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom l))
    exact Additive.toMul.injective (Over.OverMorphism.ext ((cancel_epi (Spec.map (CommRingCat.ofHom l))).1
      (congrArg (fun R => (Additive.toMul R).left) e)))
  · change Spec.map (CommRingCat.ofHom l) ≫ (Additive.toMul P).left = _
    rw [hP, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

end Arithmetic.AbelianHeights.SmoothPlaces
