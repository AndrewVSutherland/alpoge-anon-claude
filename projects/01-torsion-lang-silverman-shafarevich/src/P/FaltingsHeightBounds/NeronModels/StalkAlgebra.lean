module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.SubalgebraFunctionFieldCondition

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety L} (𝒩 : SmoothModel A R)

def specIdentityGenericPoint : 𝒩.left := 𝒩.generic (genericPoint A.toOver.left)

def presheafStalk {z : 𝒩.left} (h : specIdentityGenericPoint 𝒩 ⤳ z) :
    𝒩.left.presheaf.stalk z ⟶ A.toOver.left.functionField :=
  𝒩.left.presheaf.stalkSpecializes h ≫ 𝒩.generic.stalkMap (genericPoint A.toOver.left)

def commRingCatPresheaf (z : 𝒩.left) : CommRingCat.of R ⟶ 𝒩.left.presheaf.stalk z :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appTop ≫ 𝒩.left.presheaf.germ ⊤ z trivial

abbrev stalkAlgebraImpl (z : 𝒩.left) : Algebra R (𝒩.left.presheaf.stalk z) :=
  (commRingCatPresheaf 𝒩 z).hom.toAlgebra

def IsDomainIsFractionRingCondition_4 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : AbelianVariety L) (𝒩 : SmoothModel A R) (z : 𝒩.left) (h : specIdentityGenericPoint 𝒩 ⤳ z),
      Function.Injective (presheafStalk 𝒩 h).hom

def IsDomainIsFractionRingCondition : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : AbelianVariety L) (𝒩 : SmoothModel A R) (z : 𝒩.left) (h : specIdentityGenericPoint 𝒩 ⤳ z)
    (x : A.functionField), ∃ a b : 𝒩.left.presheaf.stalk z,
      (presheafStalk 𝒩 h).hom b ≠ 0 ∧ x * (presheafStalk 𝒩 h).hom b = (presheafStalk 𝒩 h).hom a

def AbelianVarietySmoothModelCondition_3 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety L) (𝒩 : SmoothModel A R)
    (z : 𝒩.left), letI := stalkAlgebraImpl 𝒩 z
      Algebra.EssFiniteType R (𝒩.left.presheaf.stalk z) ∧ Algebra.FormallySmooth R (𝒩.left.presheaf.stalk z)

def AbelianVarietySmoothModelCondition_2 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety L) (𝒩 : SmoothModel A R)
    (z : 𝒩.left) (h : specIdentityGenericPoint 𝒩 ⤳ z) (r : R),
      (presheafStalk 𝒩 h).hom ((commRingCatPresheaf 𝒩 z).hom r) = algebraMap L A.functionField (algebraMap R L r)

end Arithmetic.AbelianHeights.Neron.SubalgebraFunctionFieldCondition
