import P.ArithmeticMiyaokaYau.NodalCharts.ForCurves
import P.ArithmeticMiyaokaYau.NodalCharts.SmoothCurveHeightOneSpectrum

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve IsLocalRing
open scoped NNReal

def SubmoduleFieldFieldCondition : Prop := ForCurves fun {F E} _ _ _ _ _ C C' _ f i => IsModel C' f i → ∀ (m n : ℕ)
  (ξ : Fin n → submoduleField C' f i m) (s : Fin n → C'.field) (t : C'.field) (a : ℝ≥0), 0 < m → IsFrame C' f i m ξ s t → 0 < a →
    transcendentalEqFinrank C m = detDegree C' a ξ s t / finrank F E + finrank ℚ F * (n * m / 2 * Real.log a)

def ValuationSubringIsDiscreteCondition_2 : Prop := ∀ (F : Type) [Field F] (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of O)) U θ (y : 𝒳) (m k : ℕ), θ ≠ 0 → IsNodalChart f U θ → y ∈ U →
    IsThick f (maximalIdeal O) y m → (PolynomialVleftCondition f U θ y k ↔ k ≤ m)

def NumberFieldSmoothCurveCondition_25 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (l : HeightOneSpectrum (𝓞 F))
  (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l))) (i : C.X ⟶ 𝒳) (ν : ℕ),
    (∃ _ : IsIntegral 𝒳, IsProperGeometricallyReduced C _ ν f i) ↔ IsModel C f i ∧ ENat.card (Node f (maximalIdeal _)) ≤ ν

def NumberFieldSmoothCurveCondition_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (l : HeightOneSpectrum (𝓞 F)),
  rangeBound C l = nu C l ∧ (2 ≤ C.genus → sInfInsert C l = tau C l) ∧
    (∀ m, SchemeIsIntegralCondition_6 C (l.valuation F).valuationSubring m ↔ SchemeSpecCondition_4 C l m) ∧
    ∀ n, SchemeIsIntegralCondition_4 C (l.valuation F).valuationSubring n ↔ ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l)))
      (i : C.X ⟶ 𝒳), IsStable C f i ∧ n ≤ ∑ᶠ q : Node f (maximalIdeal _), q.1.2

def MatrixConditionFinrankCondition : Prop := ForCurves fun {F E} _ _ _ _ _ C C' _ f i => IsStable C' f i →
  ∀ h, NumberFieldSmoothCurveCondition_16 C h → nodeSum f / finrank F E ≤ h

def NumberFieldSmoothCurveCondition_50 (g d : ℕ) (ε A : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), finrank ℚ F ≤ d → C.genus = g → Δ = Real.log |(discr F : ℝ)| →
  (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
    transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1 ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, dimInProof C l * N l + A ∧
    NumberFieldSmoothCurveCondition_16 C ((4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : rangeBound C l ≠ 0), N l) + A) ∧
    transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1 ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : rangeBound C l ≠ 0), (sInfInsert C l + ε) * N l + A ∧
    NumberFieldSmoothCurveCondition_16 C ((4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : rangeBound C l ≠ 0), ((2 * g + 1) / (g - 1) * sInfInsert C l + ε) * N l + A)

def ArithmeticSchemeSettingCondition_2 : Prop := NumberFieldSmoothCurveCondition_3 → ∀ (g d : ℕ) (ε A : ℝ), 2 ≤ g → NumberFieldSmoothCurveCondition_50 g d ε A → BoundsWith g d ε A

def ArithmeticConditionCondition_47 : Prop := NumberFieldSmoothCurveCondition_3 → ValuationSubringMvPolynomial → NumberFieldSmoothCurveCondition_19 → ArithmeticCondition_178 → LogDiscrCondition_3 → NumberFieldSmoothCurveCondition_33 → SmoothCurveHeightOneSpectrum_2 →
  PosMatrixSubData ∧ NumberFieldSmoothCurveCondition_41 ∧ IntermediateFieldAlgebraicClosure

end Arithmetic.Parshin.SchemeSetting
