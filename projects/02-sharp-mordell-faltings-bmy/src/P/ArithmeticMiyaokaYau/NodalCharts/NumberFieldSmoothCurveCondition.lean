import P.ArithmeticMiyaokaYau.NodalCharts.NumberFieldSmoothCurveCondition4

noncomputable section

namespace Arithmetic.Parshin

open CategoryTheory Module NumberField IsDedekindDomain SmoothCurve

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)

def normLeEval (m : ℕ) : Set ℝ := {h | ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (C' : SmoothCurve E)
  (p : C'.X ⟶ C.X), IsPullbackSpecCondition p → EtaleCoordinatesPrimesCondition_2 C' m (finrank F E * h)}

def transcendentalEqFinrank (m : ℕ) : ℝ := sInf (normLeEval C m)

def NumberFieldSmoothCurveCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (m : ℕ), 2 ≤ C.genus → 0 < m →
  (normLeEval C m).Nonempty ∧ BddBelow (normLeEval C m)

def NumberFieldSmoothCurveCondition_8 : Prop := ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℕ), finrank ℚ F ≤ d →
  C.genus = g → C.PrimeIsDedekindDomainCondition S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ ν, SchemeIsIntegralCondition_2 C (l.valuation F).valuationSubring ν ∧ 3 * ν ≤ r l) →
    transcendentalEqFinrank C m - transcendentalEqFinrank C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

end Arithmetic.Parshin
