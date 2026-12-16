import P.ArithmeticMiyaokaYau.NodalCharts.SmoothCurveHeightOneSpectrum

noncomputable section

namespace Arithmetic.Parshin

open Module NumberField IsDedekindDomain SmoothCurve

structure PosMatrixSubData {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (g : ℕ) (ε A : ℝ) : Prop where
  nodal : transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    (1 + ε) * ∑ᶠ l, dimInProof C l * Real.log (Ideal.absNorm l.asIdeal) + A
  maximalIdealIdentity : transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : rangeBound C l ≠ 0), (sInfInsert C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A
  szpiroConjectureSharpOverField : NumberFieldSmoothCurveCondition_16 C ((4 * g + 2 + ε) * (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : rangeBound C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) + A)
  bothValuationIdentity : NumberFieldSmoothCurveCondition_16 C ((4 * g + 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : rangeBound C l ≠ 0), ((2 * g + 1) / (g - 1) * sInfInsert C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A)

def ComputableNumberFieldCondition : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F), 2 ≤ g → finrank ℚ F ≤ d → C.genus = g → PosMatrixSubData C g (1 / (n + 1)) (A (g, d, n))

def ComputableNumberFieldCondition_5 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F) (e : ℝ), 2 ≤ g → finrank ℚ F ≤ d → C.genus = g → e = (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : rangeBound C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) / (n + 1) + A (g, d, n) →
      NumberFieldSmoothCurveCondition_16 C ((2 * g + 1) / (g - 1) * (transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1) + e) ∧
        4 * (g - 1) * transcendentalEqFinrank C 1 ≤ g * (transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1) + e

def ComputableNumberFieldCondition_4 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F), 2 ≤ g → finrank ℚ F ≤ d → C.genus = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, rangeBound C l ≠ 0 → SchemeIsIntegralCondition_6 C (l.valuation F).valuationSubring m) →
    ∑ᶠ (l) (_ : rangeBound C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end Arithmetic.Parshin
