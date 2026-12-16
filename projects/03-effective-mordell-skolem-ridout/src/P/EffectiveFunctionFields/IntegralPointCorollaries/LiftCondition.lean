module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.CorollariesIntegralCondition
public import P.DiophantineApplications.PowerSeriesAtPoints.CorollariesIntegralCondition

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves

def SIntegralPointsBound (N : ℕ) : Prop := ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def NumberFieldEncardCondition_3 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F), c ≠ 0 →
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → G 0 < (goodPlaceIntegralPoints a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + G (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldIntegralPointsBound (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (goodPlaceIntegralPoints a b c).encard ≤ G (finrank ℚ F + H)

def CastRingHomCoeffCondition (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  SquarefreeNatDegreeCondition_2 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) →
    {p : ℤ × ℤ | mvPolynomialIteratedPreimage n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + H) ∧
      (G n * H ^ G n < |m| → {p : ℤ × ℤ | mvPolynomialIteratedPreimage n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G n)

def NumberFieldEncardCondition_2 (G : ℕ → ℕ) : Prop := ∀ n, 4 ≤ n → ∀ (F : Type) [Field F] [NumberField F] (φ : F[X]) (m : F),
  SquarefreeNatDegreeCondition_2 n φ → m ≠ 0 → {p : F × F | mvPolynomialIteratedPreimage n φ p.1 p.2 = m}.encard ≤ G (n + finrank ℚ F)

def CorollariesIntegralCondition : Prop := ∀ G G' : ℕ → ℕ, ClosedConditionDimCondition 1 G G' →
  (CorollariesCondition_4 G → SIntegralPointsBound (G' 0) ∧ NumberFieldEncardCondition_3 G' ∧ CastRingHomCoeffCondition G') ∧
    (CorollariesCondition_5 G → NumberFieldIntegralPointsBound G') ∧ (NumberFieldGenusCondition G → NumberFieldEncardCondition_2 G')

def NumberFieldCondition_22 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ht x + ht y ≤ 100 * (1 + ht a + ht b + logHeightFinrank_2 a b x) ∧
      ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ 100 * (1 + logHeightFinrank_2 a b x)

def ErrNumberFieldCondition_3 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), MvPolynomialTotalDegreeCondition_19 N Q err →
  ∀ (k : ℕ) (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), Q (10 ^ 4 * (k + 1)) (finrank ℚ F) →
    c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) →
    (2 * N (10 ^ 4 * (k + 1)) + 20 : ℕ) < T.encard → ∃ p ∈ T, logHeightFinrank_2 a b p.1 ≤ (ht a + ht b + ht c) / (k + 1) +
      2 * max 0 (err (10 ^ 4 * (k + 1)) (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + 10

def CastRingHomCoeffCondition_6 (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ),
  SquarefreeNatDegreeCondition_2 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ G n * H ^ G n ∧
    ∀ x y : ℤ, (IsCoprime x y → ∀ q : ℤ, q ∣ mvPolynomialIteratedPreimage (n - 1) φ.derivative x y →
      q ∣ mvPolynomialIteratedPreimage (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ G n * H ^ G n *
      max |mvPolynomialIteratedPreimage (n - 1) φ.derivative x y| |mvPolynomialIteratedPreimage (n - 1) (n • φ - X * φ.derivative) x y|

def CastRingHomCoeffCondition_2 (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (r : ℕ) (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  SquarefreeNatDegreeCondition_2 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, mvPolynomialIteratedPreimage n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → G (n + r) < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ G (n + r) * H ^ G (n + r) * |m|

def LiftCondition_232 : Prop := CharZeroAbsoluteValueCondition → NumberFieldCondition_10 → NumberFieldCondition_22 → ErrNumberFieldCondition_3
def LiftCondition_237 : Prop := NumberFieldCondition_10 → NumberFieldCondition_22 → ErrNumberFieldCondition_3 → ∀ G G' : ℕ → ℕ, Lift G G' →
  NumberFieldIntermediateField G → CorollariesCondition_4 G → SIntegralPointsBound (G' 0) ∧ NumberFieldEncardCondition_3 G'
def LiftCondition_218 : Prop := NumberFieldCondition_10 → NumberFieldCondition_22 → ErrNumberFieldCondition_3 → ∀ G G' : ℕ → ℕ, Lift G G' →
  NumberFieldIntermediateField G → CorollariesCondition_5 G → NumberFieldIntegralPointsBound G'
def LiftCondition_233 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → CastRingHomCoeffCondition_6 G'
def LiftCondition_224 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → CastRingHomCoeffCondition_6 G → CorollariesCondition_4 G → CastRingHomCoeffCondition_2 G'
def LiftCondition_216 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → CastRingHomCoeffCondition_2 G → CastRingHomCoeffCondition G'
def LiftCondition_238 : Prop := CharZeroSquarefreeCondition_2 → PerfectFieldOrderConditionCondition → ∀ G G' : ℕ → ℕ, Lift G G' → NumberFieldGenusCondition G →
  NumberFieldEncardCondition_2 G'

end Corollaries.Integral
