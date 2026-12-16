import P.ArithmeticMiyaokaYau.NodalCharts.NumberFieldSmoothCurveCondition3

namespace Arithmetic.Parshin

open NumberField IsDedekindDomain

def SmoothCurveHeightOneSpectrum : Prop := ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧
  SchemeIsIntegralCondition C (l.valuation ℚ).valuationSubring (1 / 2) ∧ ¬SchemeIsIntegralCondition_2 C (l.valuation ℚ).valuationSubring 0 ∧
    ¬C.GrpOverCondition (l.valuation ℚ).valuationSubring

end Arithmetic.Parshin
