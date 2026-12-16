import P.ArithmeticMiyaokaYau.SlopeInequalities.DimFinitePlace
import P.ArithmeticMiyaokaYau.SlopeInequalities.IntermediateFieldAdjoinCondition

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] {s r : ℕ} (b : Fin s → k) (u : Fin r → Fin s → k)

def SubringOrderExponentTestData (A : Finset (MvPolynomial (Fin s) ℤ)) (Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ)) : Prop :=
  (∀ a, ∀ p ∈ A, aeval b p = 0 → ∑ i, u a i * evalLeUniv b p i = 0) ∧
    ∀ n ≤ s, ∀ T : Fin n → Fin s, (∃ p ∈ Z n, aeval (b ∘ T) p = 0) ∨ LinearIndependent k fun t a => u a (T t)

end

def MvPolynomialNumberFieldCondition_10 : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), SubringOrderExponentTestData b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, CharZeroCondition v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → DepTauCardDepData w b u p
def ArithmeticCondition_183 : Prop := IntermediateFieldAdjoinCondition_3 → MvPolynomialNumberFieldCondition_10

def MvPolynomialFinrankCondition_3 : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → AlgebraicClosureCarrier, PointsImpl F b → ∃ (r : ℕ) (u : Fin r → Fin s → AlgebraicClosureCarrier), SubringOrderExponentTestData b u A Z ∧
      ZModInfFinAbsoluteValueData F b u (ε * (ht b + 1))
def ArithmeticConditionCondition_27 : Prop := NumberFieldPlaceCondition → ArithmeticCondition → MvPolynomialNumberFieldCondition_10 → MvPolynomialFinrankCondition_3

def MvPolynomialFinrankCondition_2 : Prop := ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → AlgebraicClosureCarrier, PointsImpl F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → AlgebraicClosureCarrier), IndexMatrixCondition p.2 b u ∧ ZModInfFinAbsoluteValueData F b u (ε * (ht b + 1))
def ArithmeticCondition_234 : Prop := MvPolynomialFinrankCondition_3 → CardFilterCardCondition → ArithmeticRelativeFormCarrier → MvPolynomialFinrankCondition_2

def CoreCondition_5 : Prop := NumberFieldPlaceCondition → MvPolynomialFinrankCondition_2 → SpaceContinuousOnCondition → Core → DimCondition → NumberFieldWeierstrassCurveCondition_5

end Arithmetic.Parshin.PluricanonicalDegree
