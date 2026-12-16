import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IntegralAt
import P.EffectiveAbelianVarieties.ComplexTori.HomExtOfCompEq

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

theorem IsomorphicImpl.grpInProof {K : snocLast} {A B : OverSpecGrpGaloisData K} (h : IsomorphicImpl A B) :
    Nonempty (Grp.mk A.X ≅ Grp.mk B.X) := by
  obtain ⟨f, φ, h⟩ := h
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    ChartsAndUniformization.hom_ext_of_comp_eq (S := Set.univ) (Set.image_univ ▸ ChartsAndUniformization.lNeCard (algebraMap K AlgebraicNumbers) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans ((congrArg Pt.hom (φ.map_add (.ofMul (P ≫ fst _ _)) (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm) mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one, _root_.mul_one]

theorem properSmooth : NumberFieldIsomorphicCondition := fun _ _ _ _ _ h ⟨G, proper, smooth, ⟨ψ⟩⟩ =>
  ⟨G, proper, smooth, h.grpInProof.map (· ≪≫ ψ)⟩

end ExplicitAbelianVarieties
