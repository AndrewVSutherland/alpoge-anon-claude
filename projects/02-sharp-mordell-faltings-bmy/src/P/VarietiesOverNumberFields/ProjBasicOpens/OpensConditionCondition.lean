module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.AbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial SchemeToBaseSpecToBaseData

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev submoduleMvPolynomial_5 : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  homogeneousSubmodule (Fin 2) ℚ

noncomputable abbrev schemeInProof_2 : Scheme := Proj submoduleMvPolynomial_5

theorem mvPolynomialMembership_5 (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℚ) ∈ submoduleMvPolynomial_5 1 :=
  isHomogeneous_X ℚ i

noncomputable abbrev opensInProof_2 (i : Fin 2) : schemeInProof_2.Opens :=
  Proj.basicOpen submoduleMvPolynomial_5 (X i)

noncomputable def schemeSpec : schemeInProof_2 ⟶ Spec (CommRingCat.of ℚ) :=
  Proj.toSpecZero submoduleMvPolynomial_5 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (submoduleMvPolynomial_5 0)))

@[instance_reducible]
noncomputable def schemeFunctionField [IsIntegral schemeInProof_2] :
    Algebra ℚ schemeInProof_2.functionField :=
  RingHom.toAlgebra ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ schemeSpec.appTop ≫
    schemeInProof_2.presheaf.germ ⊤ (genericPoint schemeInProof_2) trivial).hom

noncomputable def functionFieldInProof_2 [IsIntegral schemeInProof_2] [Nonempty (opensInProof_2 0)] :
    schemeInProof_2.functionField :=
  schemeInProof_2.germToFunctionField (opensInProof_2 0)
    ((Proj.basicOpenIsoAway submoduleMvPolynomial_5 (X 0) (mvPolynomialMembership_5 0) one_pos).hom
      (HomogeneousLocalization.Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 0) 1 (X 1) (by
        simpa using mvPolynomialMembership_5 1)))

def IsIntegralSchemeCondition_5 : Prop := IsIntegral schemeInProof_2

def IsProperSchemeSpecCondition : Prop := IsProper schemeSpec

def SmoothOfRelativeDimensionScheme : Prop := SmoothOfRelativeDimension 1 schemeSpec

def OpensCondition_3 : Prop := ∀ i, Nonempty (opensInProof_2 i)

def SchemeOpensCondition_2 : Prop := ∀ x : schemeInProof_2, x ∈ opensInProof_2 0 ∨ x ∈ opensInProof_2 1

def IsIntegralSchemeCondition : Prop :=
  ∀ [IsIntegral schemeInProof_2] [Nonempty (opensInProof_2 0)], functionFieldInProof_2 ≠ 0

def IsIntegralSchemeCondition_3 : Prop :=
  ∀ [IsIntegral schemeInProof_2] [Nonempty (opensInProof_2 0)] (x : schemeInProof_2),
    (x ∈ opensInProof_2 0 ↔ RegAt x functionFieldInProof_2) ∧
      (x ∈ opensInProof_2 1 ↔ RegAt x functionFieldInProof_2⁻¹)

def IsIntegralSchemeCondition_4 : Prop :=
  ∀ [IsIntegral schemeInProof_2] [Nonempty (opensInProof_2 0)] (y : schemeInProof_2.functionField),
    ((∀ x ∈ opensInProof_2 0, RegAt x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ schemeFunctionField {functionFieldInProof_2}) ∧
    ((∀ x ∈ opensInProof_2 1, RegAt x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ schemeFunctionField {functionFieldInProof_2⁻¹})

def IsIntegralSchemeCondition_2 : Prop :=
  ∀ [IsIntegral schemeInProof_2] [Nonempty (opensInProof_2 0)],
    @KaehlerDifferential.D ℚ schemeInProof_2.functionField _ _ schemeFunctionField functionFieldInProof_2 ≠ 0

def SchemeIsoCondition : Prop :=
  ∃ (pt : schemeInProof_2) (iso : schemeInProof_2.residueField pt ≃+* ℚ), ∀ c : ℚ,
    iso ((schemeInProof_2.residue pt).hom (schemeInProof_2.presheaf.germ ⊤ pt trivial
      (((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ schemeSpec.appTop).hom c))) = c

def OpensConditionCondition_2 : Prop :=
  IsIntegralSchemeCondition_5 → IsProperSchemeSpecCondition → SmoothOfRelativeDimensionScheme → OpensCondition_3 → SchemeOpensCondition_2 →
    IsIntegralSchemeCondition → IsIntegralSchemeCondition_3 → IsIntegralSchemeCondition_4 → IsIntegralSchemeCondition_2 →
    SchemeIsoCondition → DimPointCondition

end Arithmetic.V.SchemeSetting
