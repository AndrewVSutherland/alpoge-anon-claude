module
public import P.VarietiesOverNumberFields.ProjBasicOpens.OpensConditionCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def homogeneousLocalizationAway_3 :
    HomogeneousLocalization.Away submoduleMvPolynomial_5 (X 0 : MvPolynomial (Fin 2) ℚ) →+* ℚ :=
  (IsLocalization.Away.lift (X 0 : MvPolynomial (Fin 2) ℚ)
      (g := MvPolynomial.eval (Pi.single 0 1)) (by simp)).comp
    (algebraMap _ (Localization.Away (X 0 : MvPolynomial (Fin 2) ℚ)))

private noncomputable def specCommRingCat_6 : Spec (CommRingCat.of ℚ) ⟶ schemeInProof_2 :=
  Spec.map (CommRingCat.ofHom homogeneousLocalizationAway_3) ≫
    Proj.awayι submoduleMvPolynomial_5 (X 0) (mvPolynomialMembership_5 0) one_pos

theorem schemeSpecToEquivOfField : SchemeIsoCondition := by
  set p := Scheme.SpecToEquivOfField ℚ schemeInProof_2 specCommRingCat_6
  let s : ℚ →+* schemeInProof_2.residueField p.1 :=
    (schemeInProof_2.residue p.1).hom.comp ((schemeInProof_2.presheaf.germ ⊤ p.1 trivial).hom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ schemeSpec.appTop).hom)
  have hs : ∀ c, p.2.hom (s c) = c := fun c => by
    rw [← RingHom.comp_apply, Subsingleton.elim (p.2.hom.comp s) (RingHom.id ℚ)]
    rfl
  exact ⟨p.1, RingEquiv.ofBijective p.2.hom ⟨p.2.hom.injective, fun c => ⟨s c, hs c⟩⟩, hs⟩

end Arithmetic.V.SchemeSetting
