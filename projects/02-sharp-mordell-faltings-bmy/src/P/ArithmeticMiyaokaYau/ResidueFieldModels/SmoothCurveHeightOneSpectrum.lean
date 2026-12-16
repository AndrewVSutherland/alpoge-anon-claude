import P.ArithmeticMiyaokaYau.NodalCharts.Szpiro

noncomputable section

namespace Arithmetic.Parshin

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve IsLocalRing

def FunctionFieldOpensCondition {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (c : 𝒳 → 𝒳.functionField) : Prop := ∀ y, ∃ n > 0,
  ∃ (s : 𝒳.functionField) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧ ∀ z, s / c z ^ n ∈ localRing z ∧
    (z ∈ W ↔ IsUnitAt z (s / c z ^ n))

variable {F : Type} [Field F] (C : SmoothCurve F)

def SchemeIsIntegralCondition_4 (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), IsProperGeometricallyReduced C O ν t i ∧
    (∀ y, y ∈ U y ∧ IsNodalChart t (U y) (c y • ω) ∧ PolynomialVleftCondition t (U y) (c y • ω) y (m y) ∧
      ∀ z ∈ U y, IsUnitAt z (c y / c z)) ∧ FunctionFieldOpensCondition c ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (closedPoint k))).hom.FormallySmooth) ∧
        n ≤ ∑ p ∈ T, m (p (closedPoint k))

def NumberFieldSmoothCurveCondition_16 [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  IsPullbackSpecCondition p → (∀ l ∈ S, SchemeIsIntegralCondition_4 C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def NumberFieldSmoothCurveCondition_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (O : ValuationSubring F) (n : ℕ),
  O ≠ ⊤ → SchemeIsIntegralCondition_4 C O n → SchemeIsIntegralCondition_5 C O n

def ArithmeticCondition_178 : Prop := NumberFieldSmoothCurveCondition_22 fun g _ _ _ C N e => NumberFieldSmoothCurveCondition_16 C ((4 * g + 2) * N + e)

def SmoothCurveHeightOneSpectrum_6 : Prop := ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧
  SchemeIsIntegralCondition_4 C (l.valuation ℚ).valuationSubring 2

end Arithmetic.Parshin
