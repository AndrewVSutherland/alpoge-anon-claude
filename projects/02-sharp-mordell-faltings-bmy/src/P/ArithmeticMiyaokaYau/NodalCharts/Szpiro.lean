import P.ArithmeticMiyaokaYau.NodalCharts.NumberFieldSmoothCurveCondition2

noncomputable section

namespace Arithmetic.Parshin

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve IsLocalRing

variable {F : Type} [Field F] (C : SmoothCurve F)

def SchemeIsIntegralCondition_5 (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), IsProperGeometricallyReduced C O ν t i ∧
    (∀ y, y ∈ U y ∧ IsNodalChart t (U y) (c y • ω) ∧ PolynomialVleftCondition t (U y) (c y • ω) y (m y)) ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (r N : ℕ) (p : Fin r → (Spec (.of k) ⟶ 𝒳))
      (s : Fin N → 𝒳.functionField) (a : Fin r → Fin N → k),
      (∀ i, p i ≫ t = o ∧ ¬(t.stalkMap (p i (closedPoint k))).hom.FormallySmooth) ∧
      (∀ j y, s j / c y ^ 2 ∈ specialisesLeLogHeight (U y)) ∧ (∀ i j, Value (p i) (s j / c (p i (closedPoint k)) ^ 2) (a i j)) ∧
      LinearIndependent k a ∧ n ≤ ∑ i, m (p i (closedPoint k))

def NumberFieldSmoothCurveCondition_21 [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  IsPullbackSpecCondition p → (∀ l ∈ S, SchemeIsIntegralCondition_5 C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def NumberFieldSmoothCurveCondition_22 (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], SmoothCurve F → ℝ → ℝ → Prop) : Prop :=
  ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.genus = g → C.PrimeIsDedekindDomainCondition S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def NumberFieldAddSubmonoidCondition : Prop := NumberFieldSmoothCurveCondition_22 fun g _ _ _ C _ e =>
  NumberFieldSmoothCurveCondition_21 C ((2 * g + 1) / (g - 1) * (transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1) + e)

def MatrixLinearIndependentCondition_2 : Prop := NumberFieldSmoothCurveCondition_22 fun g _ _ _ C _ e => 4 * (g - 1) * transcendentalEqFinrank C 1 ≤ g * (transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1) + e

def SzpiroImpl : Prop := NumberFieldSmoothCurveCondition_22 fun g _ _ _ C N e => NumberFieldSmoothCurveCondition_21 C ((4 * g + 2) * N + e)

def LogDiscrCondition_2 : Prop := NumberFieldSmoothCurveCondition_22 fun g F _ _ C _ e => NumberFieldSmoothCurveCondition_21 C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : rangeBound C l ≠ 0), sInfInsert C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def ArithmeticCondition_310 : Prop := NumberFieldSmoothCurveCondition_22 fun g _ _ _ C N e => transcendentalEqFinrank C 1 ≤ g / 2 * N + e

def LogDiscrCondition_4 : Prop := NumberFieldSmoothCurveCondition_22 fun g F _ _ C _ e => transcendentalEqFinrank C 1 ≤ g / 2 * Real.log |(discr F : ℝ)| +
  g / (4 * (g - 1)) * ∑ᶠ (l) (_ : rangeBound C l ≠ 0), sInfInsert C l * Real.log (Ideal.absNorm l.asIdeal) + e

def NumberFieldSmoothCurveCondition_39 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (η : ℝ), 2 ≤ g → 0 < η →
  ∃ (n : ℕ) (T : Fin n → SmoothCurve F), ∀ C : SmoothCurve F, C.genus = g → (∀ l, rangeBound C l ≠ 0 → ∃ k : ℕ,
    SchemeIsIntegralCondition_5 C (l.valuation F).valuationSubring k ∧ (2 * g + 1) * sInfInsert C l + η ≤ (g - 1) * k) →
      ∃ i, C.SmoothCurveCondition (T i)

def NumberFieldSmoothCurveCondition_28 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → SmoothCurve F), ∀ C : SmoothCurve F, C.genus = g → (∀ l, rangeBound C l ≠ 0 → ∃ ν : ℕ,
    SchemeIsIntegralCondition C (l.valuation F).valuationSubring (ν / m) ∧
      SchemeIsIntegralCondition_5 C (l.valuation F).valuationSubring (ν * m)) → ∃ i, C.SmoothCurveCondition (T i)

def SmoothCurveHeightOneSpectrum_5 : Prop := ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧
  SchemeIsIntegralCondition_5 C (l.valuation ℚ).valuationSubring 2

def SmoothCurveHeightOneSpectrum_4 : Prop := ∀ m : ℕ, 0 < m → ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧
  rangeBound C l ≠ 0 ∧ SchemeIsIntegralCondition C (l.valuation ℚ).valuationSubring (1 / m) ∧
    SchemeIsIntegralCondition_5 C (l.valuation ℚ).valuationSubring m

end Arithmetic.Parshin
