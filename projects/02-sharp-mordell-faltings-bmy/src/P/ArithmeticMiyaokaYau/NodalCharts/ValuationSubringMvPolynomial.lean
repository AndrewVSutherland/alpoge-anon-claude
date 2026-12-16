import P.ArithmeticMiyaokaYau.NodalCharts.NumberFieldSmoothCurveCondition

noncomputable section

namespace Arithmetic.Parshin

open Module NumberField IsDedekindDomain SmoothCurve

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (l : HeightOneSpectrum (𝓞 F))

def rangeBound : ℕ∞ := ⨅ (ν : ℕ) (_ : SchemeIsIntegralCondition_2 C (l.valuation F).valuationSubring ν), (ν : ℕ∞)

def dimInProof : ℕ := (min ((2 * C.genus - 2 : ℕ) : ℕ∞) (3 * rangeBound C l)).toNat

def NumberFieldSmoothCurveCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), {l | rangeBound C l ≠ 0}.Finite ∧
  ∀ l, rangeBound C l = 0 ↔ C.GrpOverCondition (l.valuation F).valuationSubring

def ValuationSubringMvPolynomial : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F), finrank ℚ F ≤ d → C.genus = g → transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1 ≤
    (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| + (1 + ε) * ∑ᶠ l, dimInProof C l * Real.log (Ideal.absNorm l.asIdeal) + A

end Arithmetic.Parshin
