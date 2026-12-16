import P.PointedCurveHeights.RootDifferenceHeights.MvPolynomialIsHomogeneousCondition
import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

open NumberField Height Module Polynomial

namespace Arithmetic.MilnorWood.CurvesImpl
open CoversAndRothBounds

def NumberFieldInjectiveCondition_2 : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (α : Fin d → E), 3 ≤ d → Function.Injective α →
  (∀ v, 1 ≤ openImmersionRestriction α v) ∧ {v | openImmersionRestriction α v ≠ 1}.Finite ∧ (d - 2 : ℝ) * stepBoundInProof_2 α ≤ d * diffHeight α

def NumberFieldMonicCondition_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (f : F[X]), f.Monic → m ∣ f.natDegree →
  f.discr ≠ 0 → {w | ¬ MvPolynomialAevalCondition_14 m f w}.Finite ∧ ∀ w, MvPolynomialAevalCondition_14 m f w → ∃ (a b t : F) (g : F[X]), a ≠ 0 ∧ t ≠ 0 ∧
    g = C (t ^ m / a ^ f.natDegree) * f.comp (C a * X + C b) ∧ (∀ i, w (g.coeff i) ≤ 1) ∧ w g.discr = 1

def NumberFieldFinitePlaceCondition_56 : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (g : E[X]) (β : Fin d → E)
  (v : FinitePlace E), 3 ≤ d → g ≠ 0 → AlgebraMapLeadingCoeffCondition g β → (∀ i, v (g.coeff i) ≤ 1) → v g.discr = 1 →
    openImmersionRestriction β v = (v g.leadingCoeff)⁻¹

def NumberFieldFinitePlaceCondition_19 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (S : Set (FinitePlace F)) (u : FinitePlace E → ℝ), S.Finite → (∀ v, 0 ≤ u v) → (Function.support u).Finite →
  (∀ w ∈ S, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧ ∀ v ∈ aevalEqZero_3 E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) →
    finrank F E * primeSum S ≤ ∑ᶠ v, u v

def NumberFieldInjectiveCondition_4 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d m : ℕ)
  (f : F[X]) (α : Fin d → E), 3 ≤ d → m ∣ d → Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
    primeSum {w | ¬ MvPolynomialSubtypeCondition f w} ≤ primeSum {w | ¬ MvPolynomialAevalCondition_14 m f w} + stepBoundInProof_2 α / m / finrank F E

def ArithmeticCurvesCondition_3 : Prop := CharZeroFaithfulSMulCondition → NumberFieldMonicCondition_5

def ArithmeticCurvesCondition_5 : Prop := CharZeroFaithfulSMulCondition → NumberFieldFinitePlaceCondition_56

def ArithmeticCurvesCondition_4 : Prop := CharZeroFaithfulSMulCondition → NumberFieldFinitePlaceCondition → NumberFieldInjectiveCondition_9 → NumberFieldInjectiveCondition_2 → NumberFieldMonicCondition_5 →
    NumberFieldFinitePlaceCondition_56 → NumberFieldFinitePlaceCondition_19 → NumberFieldInjectiveCondition_4

def ArithmeticCurvesCondition : Prop := NumberFieldFinitePlaceCondition → NumberFieldInjectiveCondition_2 → NumberFieldInjectiveCondition_4 → NumberFieldFinrankCondition_112 → NumberFieldFinrankCondition_144

def ArithmeticCurvesCondition_2 : Prop := NatDegreeCoeffCondition_6 → MvPolynomialIsHomogeneousCondition_45

structure BirationalData : Prop where
  finitePlace_8 : NumberFieldInjectiveCondition_2
  curvesInProof : NumberFieldFinitePlaceCondition_19
  finitePlace_9 : ArithmeticCurvesCondition_3
  finitePlace_7 : ArithmeticCurvesCondition_5
  finitePlace_11 : ArithmeticCurvesCondition_4
  finitePlace_13 : ArithmeticCurvesCondition
  finitePlace_15 : ArithmeticCurvesCondition_2

theorem BirationalData.top (s : BirationalData) (h₁ : CharZeroFaithfulSMulCondition) (h₂ : NumberFieldFinitePlaceCondition) (h₃ : NumberFieldInjectiveCondition_9) (h₄ : NumberFieldFinrankCondition_112) (h₅ : NatDegreeCoeffCondition_6) :
    NumberFieldFinrankCondition_144 ∧ MvPolynomialIsHomogeneousCondition_45 := by
  have finitePlace_9 := s.finitePlace_9 h₁
  have finitePlace_7 := s.finitePlace_7 h₁
  have finitePlace_11 := s.finitePlace_11 h₁ h₂ h₃ s.finitePlace_8 finitePlace_9 finitePlace_7 s.curvesInProof
  have finitePlace_13 := s.finitePlace_13 h₂ s.finitePlace_8 finitePlace_11 h₄
  have finitePlace_15 := s.finitePlace_15 h₅
  exact ⟨finitePlace_13, finitePlace_15⟩

end Arithmetic.MilnorWood.CurvesImpl
