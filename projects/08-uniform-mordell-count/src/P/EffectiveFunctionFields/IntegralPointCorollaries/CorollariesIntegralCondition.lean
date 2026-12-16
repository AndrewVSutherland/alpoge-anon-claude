module
public import P.DiophantineApplications.PowerSeriesAtPoints.Base

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic.V AbcStatement Corollaries.Curves

section Defs
variable {F : Type} [Field F] [NumberField F]

def IsIntegralAtGoodPlaces (a b c x : F) : Prop := ∀ (w : FinitePlace F) (u : F), w 6 = 1 → w c = 1 → w (u ^ 4 * a) ≤ 1 →
  w (u ^ 6 * b) ≤ 1 → w (u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2)) = 1 → w (u ^ 2 * x) ≤ 1

def goodPlaceIntegralPoints (a b c : F) : Set (F × F) := {p | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ IsIntegralAtGoodPlaces a b c p.1}

def logHeightFinrank_2 (a b x : F) : ℝ := logHeight ![x ^ 6, a ^ 3, b ^ 2] / (12 * finrank ℚ F)

def mvPolynomialIteratedPreimage {R : Type} [CommRing R] (n : ℕ) (φ : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (n + 1), φ.coeff i * x ^ i * y ^ (n - i)

def SquarefreeNatDegreeCondition_2 {k : Type} [Field k] (n : ℕ) (φ : k[X]) : Prop :=
  Squarefree φ ∧ (φ.natDegree = n ∨ φ.natDegree + 1 = n)
end Defs

def PrimeDenCondition_7 : Prop := ∃ N : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def NumberFieldEncardCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (c : F), c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (goodPlaceIntegralPoints a b c).encard ≤ N

def NumberFieldFinrankCondition_364 : Prop := ∃ N : ℕ, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b c : F, c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → N < (goodPlaceIntegralPoints a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + C * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldFinrankCondition_341 : Prop := ∀ d c : ℕ, c ≠ 0 → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (goodPlaceIntegralPoints a b (c : F)).encard ≤ N

def CastRingHomCoeffCondition_3 : Prop := ∀ n, 3 ≤ n → ∃ N C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  SquarefreeNatDegreeCondition_2 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → C * H ^ C < |m| →
    {p : ℤ × ℤ | mvPolynomialIteratedPreimage n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def CastRingHomIsCoprimeCondition : Prop := ∀ n, 3 ≤ n → ∀ φ : ℤ[X], SquarefreeNatDegreeCondition_2 n (φ.map (Int.castRingHom ℚ)) → ∃ N : ℕ,
  ∀ m : ℤ, {p : ℤ × ℤ | mvPolynomialIteratedPreimage n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def NumberFieldFinrankCondition_328 : Prop := ∀ n, 4 ≤ n → ∀ d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (φ : F[X]) (m : F), SquarefreeNatDegreeCondition_2 n φ → m ≠ 0 → {p : F × F | mvPolynomialIteratedPreimage n φ p.1 p.2 = m}.encard ≤ N

def CMFieldPropertiesRangeSumCondition : Prop :=
  ((PairNumberFieldCondition_2 {1} fun C L => C * (1 + L)) → PrimeDenCondition_7 ∧ CastRingHomCoeffCondition_3 ∧ CastRingHomIsCoprimeCondition) ∧
  ((∀ d, PairNumberFieldCondition_2 {d} fun C L => C * (1 + L)) → NumberFieldEncardCondition_4) ∧
  ((PairNumberFieldCondition_2 Set.univ fun C L => C * (1 + L)) → NumberFieldFinrankCondition_364) ∧
  ((∀ d, PairNumberFieldCondition_2 {d} fun C L => L + C) → NumberFieldFinrankCondition_341) ∧ (NumberFieldFinrankCondition_63 → NumberFieldFinrankCondition_328)

def CharZeroSquarefreeCondition_2 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (φ : k[X]) (m : k), 0 < n → m ≠ 0 →
  Squarefree φ → 0 < φ.natDegree → ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K) (D : Derivation k K K),
    IsCurveFunctionField k K ∧ IsModel (C (C m) * X ^ n - C φ) t y ∧ D t = 1

def PerfectFieldOrderConditionCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (φ : k[X]) (m : k)
  (t y : K), 4 ≤ n → m ≠ 0 → SquarefreeNatDegreeCondition_2 n φ → IsCurveFunctionField k K → IsModel (C (C m) * X ^ n - C φ) t y →
    2 ≤ functionFieldGenus k K

def CharZeroAbsoluteValueCondition : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → x ≠ 0 → y ≠ 0 → 3 * x ^ 2 + a ≠ 0 →
    (∀ μ : ℝ, w (y / x) ≤ μ → w ((3 * x ^ 2 + a) / 2 / y) ≤ μ → w (3 * x * y / ((3 * x ^ 2 + a) / 2)) ≤ μ →
      IsNonarchimedeanCondition w 1 (3 * x) (μ ^ 2) ∧ IsNonarchimedeanCondition w 3 (3 * a) (μ ^ 4) ∧ IsNonarchimedeanCondition w 13 (27 * b) (μ ^ 6)) ∧
    (IsNonarchimedean w → w 6 = 1 → w a ≤ 1 → w b ≤ 1 → w x ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      (w y = 1 ∧ (w x = 1 ∨ w (x + 1) = 1)) ∨ (w ((3 * x ^ 2 + a) / 2) = 1 ∧ w (y + 1) = 1))

def NumberFieldCondition_10 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    0 ≤ logHeightFinrank_2 a b x ∧ ht x + ht y ≤ C * (1 + ht a + ht b + logHeightFinrank_2 a b x) ∧
    (∀ u : F, u ≠ 0 → logHeightFinrank_2 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = logHeightFinrank_2 a b x) ∧
    ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ C * (1 + logHeightFinrank_2 a b x) ∧
    ∀ (E : Type) [Field E] [NumberField E] (f : F →+* E), logHeightFinrank_2 (f a) (f b) (f x) = logHeightFinrank_2 a b x

def NumberFieldFinrankCondition_120 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), finrank ℚ F = d → c ≠ 0 →
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) → N < T.encard →
      ∃ p ∈ T, logHeightFinrank_2 a b p.1 ≤ η * (ht a + ht b + ht c + max 0 (err C (Real.log |(discr F : ℝ)|))) + N

def CastRingHomCoeffCondition_4 : Prop := ∀ n, 3 ≤ n → ∃ C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ), SquarefreeNatDegreeCondition_2 n (φ.map (Int.castRingHom ℚ)) →
  (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ C * H ^ C ∧ ∀ x y : ℤ,
    (IsCoprime x y → ∀ q : ℤ, q ∣ mvPolynomialIteratedPreimage (n - 1) φ.derivative x y →
      q ∣ mvPolynomialIteratedPreimage (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ C * H ^ C *
      max |mvPolynomialIteratedPreimage (n - 1) φ.derivative x y| |mvPolynomialIteratedPreimage (n - 1) (n • φ - X * φ.derivative) x y|

def CastRingHomCoeffCondition_5 : Prop := ∀ n, 3 ≤ n → ∀ r : ℕ, ∃ N : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  SquarefreeNatDegreeCondition_2 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, mvPolynomialIteratedPreimage n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → N < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ N * H ^ N * |m|

def ArithmeticCondition_150 : Prop := CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → NumberFieldIsIntegralCondition → PerfectFieldOrderConditionCondition
def ErrMonotoneCondition_2 : Prop := UnivFilterCondition → CharZeroSquarefreeCondition_2 → CharZeroDerivationCondition_4 → MvPolynomialNumberFieldCondition → CharZeroCondition.CharZeroIntermediateFieldCondition_13 → CharZeroAbsoluteValueCondition →
  NumberFieldCondition_10 → ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → TowerConstantsImpl 𝒟 err → NumberFieldFinrankCondition_120 𝒟 err
def NumberFieldFinrankCondition_218 : Prop := NumberFieldCondition_10 → NumberFieldFinrankCondition_20 → ∀ d, (NumberFieldFinrankCondition_120 {d} fun C L => C * (1 + L)) →
  ∀ (F : Type) [Field F] [NumberField F] (c : F), finrank ℚ F = d → c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (goodPlaceIntegralPoints a b c).encard ≤ N
def EncardUnivCondition : Prop :=
  (∃ N : ℕ, ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (goodPlaceIntegralPoints a b 1).encard ≤ N) → PrimeDenCondition_7
def UnivTowerConstantsCondition : Prop := NumberFieldCondition_10 → (NumberFieldFinrankCondition_120 Set.univ fun C L => C * (1 + L)) → NumberFieldFinrankCondition_364
def TowerConstantsUniformCondition : Prop := NumberFieldCondition_10 → NumberFieldFinrankCondition_20 → (∀ d, NumberFieldFinrankCondition_120 {d} fun C L => L + C) → NumberFieldFinrankCondition_341
def TowerConstantsUniformCondition_2 : Prop := UnivFilterCondition → CharZeroSquarefreeCondition_2 → CharZeroDerivationCondition_4 → MvPolynomialNumberFieldCondition → CharZeroCondition.CharZeroIntermediateFieldCondition_13 → CastRingHomCoeffCondition_4 →
  (TowerConstantsImpl {1} fun C L => C * (1 + L)) → CastRingHomCoeffCondition_5
def UniformCondition_2 : Prop := CastRingHomCoeffCondition_5 → CastRingHomCoeffCondition_3 ∧ CastRingHomIsCoprimeCondition
def CorollariesIntegralCondition_2 : Prop := CharZeroSquarefreeCondition_2 → PerfectFieldOrderConditionCondition → NumberFieldFinrankCondition_63 → NumberFieldFinrankCondition_328

end Corollaries.Integral
