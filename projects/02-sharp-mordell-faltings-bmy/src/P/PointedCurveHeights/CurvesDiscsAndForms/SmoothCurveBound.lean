import P.PointedCurveHeights.CurvesDiscsAndForms.IsPolarForm
import P.PointedCurveHeights.CurvesDiscsAndForms.HeightWith
import P.PointedCurveHeights.CurvesDiscsAndForms.SmoothCurvePair

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

section
variable {F : Type} [Field F] [NumberField F]

def Pair.PrimeIsDedekindDomainCondition (P : Pair F) (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, P.SpaceDetIdentityCondition (l.valuation F).valuationSubring

def bound (S : Finset (HeightOneSpectrum (𝓞 F))) (a b B : ℝ) : ℝ :=
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B

end

def DiscHeightAt (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (x : C.Point)
  j S, finrank ℚ F ≤ r → C.genus = g → OrderLocalRingCondition x j → C.PrimeIsDedekindDomainCondition S →
    HeightLe g (regularOff j) (bound S (1 + ε) (1 + ε) B)

def PairHeightAt (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) j I S,
  finrank ℚ F ≤ r → P.C.genus = g → P.degree = n → OrderLocalRingCondition P.x j → P.SubalgebraCondition_2 j I → P.PrimeIsDedekindDomainCondition S →
    DivisorHeightLe g I (bound S (1 + ε) (1 + ε) B)

def PoleHeightAt (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) j (y : Fin n → P.C.Point) (χ : Fin n → regularOff j →ₐ[F] F) S, finrank ℚ F ≤ r →
  P.C.genus = g → OrderLocalRingCondition P.x j → Function.Injective y → (P.Δ : Set P.C.X) = .range (fun i => (y i).valuationLtOne_4) →
  (∀ i, ExpCondition_5 j (y i) (χ i)) → P.PrimeIsDedekindDomainCondition S → ∃ χ' : Fin n → extend (regularOff j) E →ₐ[E] E, SamePoints χ χ' ∧
    ∀ m : ℕ, 0 < m → PolarFormsLe m χ' (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def LineHeightWith (n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) u f (α : Fin n → E) S, finrank ℚ F ≤ r → P.LocalRingMonicCondition u f →
  f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.PrimeIsDedekindDomainCondition S → diffHeight α / finrank F E ≤ bound S a b B

def SeparableCondition : Prop := ∀ n : ℕ, 3 ≤ n → ∀ c < (1 : ℝ), ∀ c' B, ¬ LineHeightWith n 1 c c' B ∧ ¬ LineHeightWith n n c' c B

def NumberFieldPairCondition_8 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ g : ℕ, 0 < g → ∃ P : Pair F, P.C.genus = g ∧ P.degree = 2) ∧ ∀ P : Pair F, 0 < P.C.genus → ∃ S, P.PrimeIsDedekindDomainCondition S

end Arithmetic.SmoothCurve
