module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CastRingHomSeparableCondition
public import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def UniformSeparableConditionCondition : Prop := UniformImpl → SeparableCondition_2

def SeparableConditionCondition_13 : Prop := SharpInequalityAtCondition → SeparableCondition

def NumberFieldSeparableCondition_7 : Prop := ∀ (F : Type) [Field F] [NumberField F], LogarithmicRadicalCondition_3 F → SeparableCondition_3 F

def SeparableConditionCondition_19 : Prop := SeparableCondition_2 → CastRingHomSeparableCondition_2

def LogarithmicRadicalCondition_2 (F : Type) [Field F] [NumberField F] (δ B : ℝ) : Prop :=
  ∀ y : F, y ≠ 0 → y ≠ 1 → ht y ≤ (1 + δ) * (logarithmicRadical y + B)

def NumberFieldCondition_43 (f : ℚ[X]) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), LogarithmicRadicalCondition_2 F δ B → AevalNatDegreeCondition F f ε (B + C)

def SeparableCondition_12 : Prop := ∀ f : ℚ[X], f.Separable → NumberFieldCondition_43 f

def sumInProof_2 {F : Type} [Field F] [NumberField F] (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def aevalNcard (f : ℚ[X]) : ℕ := {z : ℂ | aeval z f = 0 ∧ ∀ q : ℚ, (q : ℂ) ≠ z}.ncard

def NumberFieldLogCondition_32 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ B : ℝ), 0 ≤ δ → LogarithmicRadicalCondition_2 F δ B → -log 2 ≤ B

def NumberFieldSumCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → sumInProof_2 y ≤ ht y

def IsCoprimeNumberFieldCondition : Prop :=
  ∀ p q : ℚ[X], IsCoprime p q → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x q ≠ 0 →
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤ c

def NumberFieldHeightOneSpectrum_30 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), n ≠ 0 →
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : (n : 𝓞 F) ∈ v.asIdeal), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
      ≤ log n

def NumberFieldLogCondition_37 : Prop :=
  ∀ f g : ℚ[X], f ≠ 0 → g ∣ f → ∀ ε : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    -log 2 ≤ B → AevalNatDegreeCondition F f ε B → AevalNatDegreeCondition F g ε (B + C)

def CardPolynomialCondition : Prop :=
  ∀ l : Finset ℚ, 2 ≤ l.card → ∃ a c : ℚ → ℕ, (∀ i ∈ l, a i = 0 ∨ c i = 0) ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree = (∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i) ≠ ∏ i ∈ l, (X - Polynomial.C i) ^ c i ∧
    ((∏ i ∈ l, (X - Polynomial.C i) ^ a i) - ∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree + l.card =
      (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree + 1

def PolynomialCondition_5 : Prop :=
  ∀ (c : ℚ) (l : Finset ℚ), c ≠ 0 → NumberFieldCondition_43 (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i))

def NatDegreeSeparableCondition : Prop :=
  ∀ p g : ℚ[X], 1 ≤ p.natDegree → g.Separable → (∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) →
    ∃ G : ℚ[X], g.comp p = derivative p * G ∧ G.Separable ∧ ∃ N : ℕ, g.comp p ∣ G ^ N

def NatDegreeDerivativeCondition : Prop :=
  ∀ p g G : ℚ[X], 1 ≤ p.natDegree → g.comp p = derivative p * G → G ≠ 0 → (∃ N : ℕ, g.comp p ∣ G ^ N) →
    NumberFieldCondition_43 g → NumberFieldCondition_43 G

def SeparableAevalNcardCondition : Prop :=
  ∀ f : ℚ[X], f.Separable → aevalNcard f = 0 →
    ∃ (c : ℚ) (l : Finset ℚ), c ≠ 0 ∧ f = Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)

def SeparableAevalNcardCondition_2 : Prop :=
  ∀ f : ℚ[X], f.Separable → 0 < aevalNcard f → ∃ p g G : ℚ[X], 1 ≤ p.natDegree ∧ g.Separable ∧
    aevalNcard g < aevalNcard f ∧ g.comp p = derivative p * G ∧ G ≠ 0 ∧
    (∃ N : ℕ, g.comp p ∣ G ^ N) ∧ f ∣ G

def PolynomialConditionCondition_3 : Prop :=
  NumberFieldSumCondition → IsCoprimeNumberFieldCondition → NumberFieldHeightOneSpectrum_30 → NumberFieldLogCondition_32 → CardPolynomialCondition → PolynomialCondition_5

def CorollariesCondition_645 : Prop := NumberFieldSumCondition → IsCoprimeNumberFieldCondition → NumberFieldHeightOneSpectrum_30 → NumberFieldLogCondition_37

def CorollariesCondition_692 : Prop :=
  NumberFieldSumCondition → IsCoprimeNumberFieldCondition → NumberFieldHeightOneSpectrum_30 → NumberFieldLogCondition_32 → NatDegreeDerivativeCondition

def CorollariesCondition_625 : Prop := NatDegreeSeparableCondition → SeparableAevalNcardCondition_2

def PolynomialConditionSeparable : Prop :=
  NumberFieldLogCondition_32 → NumberFieldLogCondition_37 → PolynomialCondition_5 → NatDegreeDerivativeCondition → SeparableAevalNcardCondition → SeparableAevalNcardCondition_2 → SeparableCondition_12

def SeparableConditionCondition_23 : Prop := SeparableCondition_12 → UniformSeparableConditionCondition

def SeparableConditionCondition_3 : Prop := SeparableCondition_12 → SeparableConditionCondition_13

def SeparableConditionCondition_20 : Prop := SeparableCondition_12 → NumberFieldSeparableCondition_7

def IsPowerful (m : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ^ 2 ∣ m

def primeFactorsSup (m : ℕ) : ℕ := m.primeFactors.sup id

def castRingHomRootMultiplicity (f : ℤ[X]) : ℕ :=
  {z : ℂ | (f.map (Int.castRingHom ℂ)).rootMultiplicity z = 1}.ncard

def CastRingHomSeparableCondition_10 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    rangeNatDegree f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - ε) ≤ (naturalRadical (rangeNatDegree f a b).natAbs : ℝ)

def CastRingHomSeparableCondition_7 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℤ, n ≠ 0 →
    f.eval n ≠ 0 → c * |(n : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (naturalRadical (f.eval n).natAbs : ℝ)

def CastRingHomSeparableCondition_61 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℤ,
    (N : ℤ) ≤ |n| → c * log |(n : ℝ)| ≤ (primeFactorsSup (f.eval n).natAbs : ℝ)

def EvalPrimeConditionCondition : Prop :=
  ∀ f : ℤ[X], 3 ≤ castRingHomRootMultiplicity f → {n : ℤ | f.eval n ≠ 0 ∧ IsPowerful (f.eval n)}.Finite

def IsCoprimePrimeConditionCondition_2 : Prop :=
  {q : ℤ × ℤ | q.2 ≠ 0 ∧ IsCoprime q.1 q.2 ∧ ∀ k : ℕ, k < 5 → q.1 + k * q.2 ≠ 0 ∧ IsPowerful (q.1 + k * q.2)}.Finite

def IsAlgebraicIrrationalCondition : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (a : ℤ) (b : ℕ), 0 < b →
    c / (b : ℝ) ^ (2 + ε) ≤ |α - a / b|

def HeightOneSpectrumSeparableCondition (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → ℚ[X]) (m : ι → ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (∀ i, (f i).Separable) → Pairwise (fun i j => IsCoprime (f i) (f j)) → (∀ i, 1 ≤ m i) →
    2 < ∑ i, ((f i).natDegree : ℝ) * (1 - 1 / (m i : ℝ)) →
    {x : F | ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F x ≤ 1 → ∀ i,
      v.valuation F (aeval x (f i)) = 1 ∨ v.valuation F (aeval x (f i)) ≤ WithZero.exp (-(m i : ℤ))}.Finite

def IsGoormaghtighSolution (x y m n : ℕ) : Prop :=
  2 ≤ x ∧ x < y ∧ 3 ≤ n ∧ n < m ∧ ∑ i ∈ Finset.range m, x ^ i = ∑ i ∈ Finset.range n, y ^ i

def GoormaghtighFinite : Prop := {t : ℕ × ℕ × ℕ × ℕ | IsGoormaghtighSolution t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite

def CorollariesCondition_660 : Prop := CastRingHomSeparableCondition_2 → CastRingHomSeparableCondition_10

def CorollariesCondition_654 : Prop := CastRingHomSeparableCondition_2 → CastRingHomSeparableCondition_7

def CorollariesCondition_696 : Prop := CastRingHomSeparableCondition_7 → CastRingHomSeparableCondition_61

def CorollariesCondition_585 : Prop := CastRingHomSeparableCondition_2 → EvalPrimeConditionCondition

def CorollariesCondition_599 : Prop := CastRingHomSeparableCondition_2 → IsCoprimePrimeConditionCondition_2

def CorollariesCondition_536 : Prop := CastRingHomSeparableCondition_2 → IsAlgebraicIrrationalCondition

def NumberFieldSeparableCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F], SeparableCondition_3 F → HeightOneSpectrumSeparableCondition F

def QualitativeNaturalAbcCondition_37 : Prop := QualitativeNaturalAbc → EvalPrimeConditionCondition → GoormaghtighFinite

end Corollaries
