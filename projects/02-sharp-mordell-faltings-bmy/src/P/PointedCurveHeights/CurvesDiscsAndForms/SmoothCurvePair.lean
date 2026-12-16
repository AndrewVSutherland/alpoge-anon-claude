import P.PointedCurveHeights.CurvesDiscsAndForms.DivisorReduction
import P.PointedCurveHeights.CurvesDiscsAndForms.CurveFunctionFieldsAndPlaces

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries

def VanishesAt {X : Scheme.{0}} [IsIntegral X] (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

variable {F : Type} [Field F]

def SchemeSpecCondition_5 (C : SmoothCurve F) (T : Set C.X) (O : ValuationSubring F) : Prop := ∃ (𝒳 Z : Scheme.{0})
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳), Smooth t ∧ IsProper t ∧
    IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ IsClosedImmersion z ∧ Etale (z ≫ t) ∧
      i ⁻¹' Set.range z = T

variable (F) in
structure Pair : Type 1 where
  C : SmoothCurve F
  x : C.Point
  Δ : Finset C.X
  closed : ∀ y ∈ Δ, IsClosed {y}
  off : x.valuationLtOne_4 ∉ Δ

namespace Pair
variable (P : Pair F)

def degree : ℕ := ∑ y ∈ P.Δ, P.C.hom.residueDegree y

def SpaceDetIdentityCondition (O : ValuationSubring F) : Prop := P.C.SchemeSpecCondition_5 (insert P.x.valuationLtOne_4 P.Δ) O

def SubalgebraCondition_2 (j : P.C.field →ₐ[F] F⸨X⸩) (I : Ideal (regularOff j)) : Prop :=
  ∀ f (a : regularOff j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ P.Δ, VanishesAt y f)

def LocalRingMonicCondition (u : P.C.field) (f : F[X]) : Prop := F⟮u⟯ = ⊤ ∧ u ∉ localRing P.x.valuationLtOne_4 ∧ f.Monic ∧
  ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt y (aeval u p)

end Pair

def ExpCondition_5 {C : SmoothCurve F} (j : C.field →ₐ[F] F⸨X⸩) (y : C.Point) (χ : regularOff j →ₐ[F] F) : Prop :=
  ∀ f (a : regularOff j), j f = a.1 → VanishesAt y.valuationLtOne_4 (f - algebraMap F _ (χ a))

def PerfectFieldPairCondition_2 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (P : Pair F) j, OrderLocalRingCondition P.x j →
  IsPointedCurve P.C.genus (regularOff j) ∧
    ∃ I, P.SubalgebraCondition_2 j I ∧ I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (regularOff j ⧸ I) = P.degree

def PerfectFieldSmoothCurveCondition_4 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F) (x : C.Point) j
  (I : Ideal (regularOff j)), OrderLocalRingCondition x j → I ≠ ⊥ → I.IsRadical → ∃ Δ h h', (Pair.mk C x Δ h h').SubalgebraCondition_2 j I

def IterateClass : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F) (x : C.Point) j, OrderLocalRingCondition x j →
  ∃ e : {y : C.Point // y ≠ x} ≃ (regularOff j →ₐ[F] F), ∀ y χ, ExpCondition_5 j y.1 χ ↔ χ = e y

def PerfectFieldPairCondition : Prop := ∀ (F : Type) [Field F] [PerfectField F], (∀ P : Pair F, (P.C.genus = 0 ↔ ∃ u f,
  P.LocalRingMonicCondition u f) ∧ ∀ u f, P.LocalRingMonicCondition u f → f.Separable ∧ f.natDegree = P.degree) ∧
    ∀ f : F[X], f.Monic → f.Separable → ∃ (P : Pair F) (u : P.C.field), P.LocalRingMonicCondition u f

def NumberFieldPairCondition_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (∀ j I, 0 < P.C.genus → OrderLocalRingCondition P.x j → P.SubalgebraCondition_2 j I →
    (P.SpaceDetIdentityCondition O ↔ DivisorReduction P.C.genus I w.1)) ∧ ∀ u f, P.LocalRingMonicCondition u f → (P.SpaceDetIdentityCondition O ↔ MvPolynomialSubtypeCondition f w)

def NumberFieldFinrankCondition_77 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (x : C.Point)
  (w : FinitePlace F) (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (C.GrpOverCondition O ↔ C.SchemeSpecCondition_5 {x.valuationLtOne_4} O) ∧
      ∀ j, 0 < C.genus → OrderLocalRingCondition x j → (C.GrpOverCondition O ↔ GoodReduction C.genus (regularOff j) w.1)

def generatorsCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F)
  (I : Ideal A) (w : FinitePlace F), Function.Injective χ → (∀ a, a ∈ I ↔ ∀ i, χ i a = 0) →
    (DivisorReduction g I w.1 ↔ MarkedReduction g χ w.1)

end Arithmetic.SmoothCurve
