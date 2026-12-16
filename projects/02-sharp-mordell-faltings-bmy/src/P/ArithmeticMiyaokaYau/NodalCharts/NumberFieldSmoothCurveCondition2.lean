import P.ArithmeticMiyaokaYau.NodalCharts.NumberFieldSmoothCurveCondition3
import P.ArithmeticMiyaokaYau.NodalCharts.ValuationSubringMvPolynomial

noncomputable section

namespace Arithmetic.Parshin

open Module NumberField IsDedekindDomain SmoothCurve

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (l : HeightOneSpectrum (𝓞 F))

def sInfInsert : ℝ :=
  sInf (insert (2 * C.genus - 2 : ℝ) (addBound_20 C.genus '' {s | SchemeIsIntegralCondition C (l.valuation F).valuationSubring s}))

def NumberFieldSmoothCurveCondition_32 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (l : HeightOneSpectrum (𝓞 F)),
  2 ≤ C.genus → 0 ≤ sInfInsert C l ∧ sInfInsert C l ≤ dimInProof C l ∧
    ∀ s, SchemeIsIntegralCondition C (l.valuation F).valuationSubring s → sInfInsert C l ≤ addBound_20 C.genus s

def NumberFieldSmoothCurveCondition_19 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F), finrank ℚ F ≤ d → C.genus = g → transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : rangeBound C l ≠ 0), (sInfInsert C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A

end Arithmetic.Parshin
