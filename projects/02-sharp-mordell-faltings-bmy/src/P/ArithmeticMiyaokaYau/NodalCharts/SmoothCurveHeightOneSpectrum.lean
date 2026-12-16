import P.ArithmeticMiyaokaYau.ResidueFieldModels.SmoothCurveHeightOneSpectrum

noncomputable section

namespace Arithmetic.Parshin

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve IsLocalRing

def SchemeIsIntegralCondition_6 {F : Type} [Field F] (C : SmoothCurve F) (O : ValuationSubring F) (m : ℕ) : Prop := ∃ (ν : ℕ)
  (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (U : 𝒳 → 𝒳.Opens)
  (ω : Ω[𝒳.functionField⁄Base t]) (c : 𝒳 → 𝒳.functionField), IsProperGeometricallyReduced C O ν t i ∧ FunctionFieldOpensCondition c ∧
    ∀ y, y ∈ U y ∧ IsNodalChart t (U y) (c y • ω) ∧ ∀ z ∈ U y, IsUnitAt z (c y / c z) ∧
      (¬(t.stalkMap z).hom.FormallySmooth → PolynomialVleftCondition t (U y) (c y • ω) z m)

def ArithmeticCondition_274 : Prop := NumberFieldSmoothCurveCondition_22 fun g _ _ _ C _ e => NumberFieldSmoothCurveCondition_16 C ((2 * g + 1) / (g - 1) * (transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1) + e)

def LogDiscrCondition_3 : Prop := NumberFieldSmoothCurveCondition_22 fun g F _ _ C _ e => NumberFieldSmoothCurveCondition_16 C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : rangeBound C l ≠ 0), sInfInsert C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def NumberFieldSmoothCurveCondition_33 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → SmoothCurve F), ∀ C : SmoothCurve F, C.genus = g →
    (∀ l, rangeBound C l ≠ 0 → SchemeIsIntegralCondition_6 C (l.valuation F).valuationSubring m) → ∃ i, C.SmoothCurveCondition (T i)

def SmoothCurveHeightOneSpectrum_2 : Prop := ∀ m : ℕ, 0 < m → ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧
  rangeBound C l ≠ 0 ∧ SchemeIsIntegralCondition_6 C (l.valuation ℚ).valuationSubring m ∧ SchemeIsIntegralCondition_4 C (l.valuation ℚ).valuationSubring m

end Arithmetic.Parshin
