import Mathlib

noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

def SmoothCurve.specialisesLeLogHeight {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) : Set X.functionField :=
  {f | ∃ (h : genericPoint X ∈ U) (a : Γ(X, U)), X.presheaf.germ U _ h a = f}

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants C.hom).toAlgebra

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)

def genus : ℕ := finrank F C.forms

def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

def Point.valuationLtOne_4 {C : SmoothCurve F} (x : C.Point) : C.X := x.1 (IsLocalRing.closedPoint F)

def GrpOverCondition (O : ValuationSubring F) : Prop := ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))

def SmoothCurveCondition (C' : SmoothCurve F) : Prop := ∃ e : C.X ≅ C'.X, e.hom ≫ C'.hom = C.hom

def submoduleField_2 (U : C.X.Opens) : Submodule F C.field := Submodule.span F (specialisesLeLogHeight U)

def ChartMvPolynomialChartAtSourceData (U V : C.X.Opens) : Prop := IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤

abbrev SubmoduleFieldSubmoduleOfCarrier (U V : C.X.Opens) : Type :=
  C.submoduleField_2 (U ⊓ V) ⧸ (C.submoduleField_2 U ⊔ C.submoduleField_2 V).submoduleOf (C.submoduleField_2 (U ⊓ V))

def PerfectFieldSmoothCurveCondition_3 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F), FiniteDimensional F C.forms ∧
  (∃ U V, C.ChartMvPolynomialChartAtSourceData U V) ∧ ∀ U V, C.ChartMvPolynomialChartAtSourceData U V → FiniteDimensional F (C.SubmoduleFieldSubmoduleOfCarrier U V) ∧ finrank F (C.SubmoduleFieldSubmoduleOfCarrier U V) = C.genus

def BirationalImpl : Prop := ∀ (F : Type) [Field F] (C C' : SmoothCurve F),
  C.SmoothCurveCondition C' ↔ Nonempty (C.field ≃ₐ[F] C'.field)

open NumberField IsDedekindDomain

def UniformPoints (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
  ENat.card C.Point ≤ G (C.genus + finrank ℚ F)

def PrimeIsDedekindDomainCondition {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Prop := ∀ l ∉ S, C.GrpOverCondition (l.valuation F).valuationSubring

def NumberFieldHeightOneSpectrum_32 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
  2 ≤ g → ∃ (n : ℕ) (C : Fin n → SmoothCurve F), ∀ C' : SmoothCurve F, C'.genus = g → C'.PrimeIsDedekindDomainCondition S →
    ∃ i, C'.SmoothCurveCondition (C i)

def IntermediateFieldAlgebraicClosure : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))), C.genus = g ∧ Nonempty C.Point ∧ C.PrimeIsDedekindDomainCondition S

end SmoothCurve
end Arithmetic
