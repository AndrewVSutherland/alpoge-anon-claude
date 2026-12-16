module
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition
public import P.DiophantineApplications.SuperellipticHeights.Superelliptic
public import P.DiophantineApplications.AbcStatementSettings.Pair
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def MonicNatDegreeCondition_20 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (a b : ℤ) (y : ℚ), 0 < b → IsCoprime a b → y ≠ 0 →
      y ^ 2 = aeval ((a : ℚ) / (b : ℚ) ^ 2) f →
        c * max |(a : ℝ)| ((b : ℝ) ^ 2) ^ ((1 : ℝ) / 2 - ε) ≤ (naturalRadical b.natAbs : ℝ)

def MonicNatDegreeCondition_19 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (a b : ℤ) (y : ℚ), 0 < b → IsCoprime a b → y ≠ 0 →
      y ^ 2 = aeval ((a : ℚ) / (b : ℚ) ^ 2) f →
        c * max |(a : ℝ)| ((b : ℝ) ^ 2) ^ (1 - ε) ≤ (b : ℝ) ^ 2

def MonicNatDegreeCondition_16 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ S : Finset ℕ,
    {t : ℤ × ℤ × ℚ | 0 < t.2.1 ∧ IsCoprime t.1 t.2.1 ∧ t.2.2 ≠ 0 ∧
      t.2.2 ^ 2 = aeval ((t.1 : ℚ) / (t.2.1 : ℚ) ^ 2) f ∧ ∀ p ∈ t.2.1.natAbs.primeFactors, p ∈ S}.Finite

def MonicNatDegreeCondition_24 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    {t : ℤ × ℤ × ℚ | 0 < t.2.1 ∧ IsCoprime t.1 t.2.1 ∧ t.2.2 ≠ 0 ∧
      t.2.2 ^ 2 = aeval ((t.1 : ℚ) / (t.2.1 : ℚ) ^ 2) f ∧ IsPowerful t.2.1}.Finite

def CorollariesCondition_697 : Prop := CastRingHomSeparableCondition_2 → MonicNatDegreeCondition_20

def CorollariesCondition_684 : Prop := CastRingHomSeparableCondition_2 → MonicNatDegreeCondition_19

def CorollariesCondition_621 : Prop := CastRingHomSeparableCondition_2 → MonicNatDegreeCondition_16

def CorollariesCondition_531 : Prop := CastRingHomSeparableCondition_2 → MonicNatDegreeCondition_24

def CastRingHomSeparableCondition : Prop :=
  ∀ (f : ℤ[X]) (m : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ m →
    0 < (f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m → ∀ ε > (0 : ℝ), ∃ C : ℝ,
      ∀ a b d y : ℤ, IsCoprime a b → rangeNatDegree f a b ≠ 0 → d * y ^ m = rangeNatDegree f a b →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m - ε) ≤
          C * |(d : ℝ)| ^ (1 - 1 / (m : ℝ))

def CastRingHomSeparableCondition_60 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 5 ≤ f.natDegree →
    {p : ℚ × ℚ | p.2 ^ 2 = aeval p.1 f}.Finite

def CastRingHomSeparableCondition_77 : Prop :=
  ∀ (f : ℤ[X]) (m : ℕ) (d : ℤ), (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ m →
    0 < (f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m →
      {q : ℤ × ℤ | IsCoprime q.1 q.2 ∧ rangeNatDegree f q.1 q.2 ≠ 0 ∧
        ∃ y : ℤ, d * y ^ m = rangeNatDegree f q.1 q.2}.Finite

open Classical in
def CharZeroIsAlgClosureCondition_2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 5 ≤ f.natDegree → ∀ ε > (0 : ℝ), ∃ C : ℝ,
    ∀ X : ℕ, 1 ≤ X →
      ((((Finset.Icc (-(X : ℤ)) X).filter fun d : ℤ => Squarefree d ∧
        ∃ a b y : ℤ, IsCoprime a b ∧ y ≠ 0 ∧ d * y ^ 2 = rangeNatDegree f a b).card : ℕ) : ℝ) ≤
          C * (X : ℝ) ^ (2 / ((f.natDegree : ℝ) - 4) + ε)

def CorollariesCondition_523 : Prop := CastRingHomSeparableCondition_2 → CastRingHomSeparableCondition

def CorollariesCondition_456 : Prop := CastRingHomSeparableCondition_2 → CastRingHomSeparableCondition_60

def CorollariesCondition_559 : Prop := CastRingHomSeparableCondition_2 → CastRingHomSeparableCondition_77

def CorollariesCondition_553 : Prop := CastRingHomSeparableCondition_2 → CharZeroIsAlgClosureCondition_2

def rangeInProof_102 (k n : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i)

def NaturalRadicalRangeCondition : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ (naturalRadical (rangeInProof_102 k n) : ℝ)

def LogRangeCondition_3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((k : ℝ) - 1 - ε) * log n / log 4 ≤ (primeFactorsSup (rangeInProof_102 k n) : ℝ)

def PrimeConditionRangeCondition : Prop :=
  ∀ k : ℕ, 3 ≤ k → {n : ℕ | 1 ≤ n ∧ IsPowerful (rangeInProof_102 k n : ℤ)}.Finite

def PrimeConditionCondition_43 : Prop :=
  ∀ k : ℕ, 3 ≤ k → {n : ℕ | k ≤ n ∧ IsPowerful (n.choose k : ℤ)}.Finite

def CorollariesCondition_659 : Prop := CastRingHomSeparableCondition_2 → NaturalRadicalRangeCondition

def CorollariesCondition_555 : Prop := CastRingHomSeparableCondition_2 → LogRangeCondition_3

def CorollariesCondition_633 : Prop := CastRingHomSeparableCondition_2 → PrimeConditionRangeCondition

def CorollariesCondition_646 : Prop := CastRingHomSeparableCondition_2 → PrimeConditionCondition_43

def CoprimeNaturalRadicalCondition_3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → {q : (ℕ × ℕ) × (ℕ × ℕ) | 0 < q.1.1 ∧ 0 < q.1.2 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧
    q.1.1.Coprime q.1.2 ∧ q.2.1.Coprime q.2.2 ∧ q.1 ≠ q.2 ∧
    ∀ i < k, naturalRadical (q.1.1 + i * q.1.2) = naturalRadical (q.2.1 + i * q.2.2)}.Finite

def CorollariesCondition_525 : Prop := CastRingHomSeparableCondition_2 → CoprimeNaturalRadicalCondition_3

def CastRingHomSeparableCondition_92 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.eval 0 ≠ 0 → ∀ a : ℕ, 2 ≤ a → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ n : ℕ, f.eval ((a : ℤ) ^ n) ≠ 0 →
      c * (a : ℝ) ^ ((n : ℝ) * ((f.natDegree : ℝ) - ε)) ≤ (naturalRadical (f.eval ((a : ℤ) ^ n)).natAbs : ℝ)

def CastRingHomSeparableCondition_72 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.eval 0 ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ n : ℕ, f.eval (n.factorial : ℤ) ≠ 0 →
      c * (n.factorial : ℝ) ^ ((f.natDegree : ℝ) - ε) ≤ (naturalRadical (f.eval (n.factorial : ℤ)).natAbs : ℝ)

def CastRingHomSeparableCondition_93 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ S : Finset ℕ,
    {x : ℤ | f.eval x ≠ 0 ∧ ∀ p ∈ (f.eval x).natAbs.primeFactors, p ∈ S}.Finite

def CorollariesCondition_534 : Prop := CastRingHomSeparableCondition_2 → CastRingHomSeparableCondition_92

def CorollariesCondition_519 : Prop := CastRingHomSeparableCondition_2 → CastRingHomSeparableCondition_72

def CorollariesCondition_644 : Prop := CastRingHomSeparableCondition_2 → CastRingHomSeparableCondition_93

def MvPolynomialIsHomogeneousCondition_7 : Prop :=
  ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ x y A B : ℤ, y ^ 2 = x ^ 3 + A * x + B → x * y * A * B ≠ 0 →
      MvPolynomial.eval ![y ^ 2, -x ^ 3, -(A * x), -B] G ≠ 0 →
        |(x : ℝ)| ≤ C * max (|(A : ℝ)| ^ ((1 : ℝ) / 2)) (|(B : ℝ)| ^ ((1 : ℝ) / 3)) ^ (10 + ε)

def CorollariesCondition_369 : Prop := MvPolynomialIsHomogeneousCondition_15 → MvPolynomialIsHomogeneousCondition_7

def HeightOneSpectrumValuationCondition_3 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ α β a b : F, α ≠ 0 → β ≠ 0 → a ≠ 0 → b ≠ 0 → (∀ k : ℕ, 0 < k → (α / β) ^ k ≠ 1) →
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, a * α ^ n + b * β ^ n ≠ 0 →
      (1 - ε) * n * ht (α / β) - C ≤
        (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F α = 1 ∧ v.valuation F β = 1 ∧
          v.valuation F a = 1 ∧ v.valuation F b = 1 ∧ v.valuation F (a * α ^ n + b * β ^ n) < 1),
            log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def HeightOneSpectrumValuationCondition_2 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ α : F, α ≠ 0 → (∀ k : ℕ, 0 < k → α ^ k ≠ 1) →
    {v : HeightOneSpectrum (𝓞 F) | ∃ n : ℕ, 0 < n ∧ v.valuation F (α ^ n - 1) = WithZero.exp (-1 : ℤ)}.Infinite

def corollariesInProof_509 (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * corollariesInProof_509 P Q (n + 1) - Q * corollariesInProof_509 P Q n

def IsCoprimePrimeConditionCondition_3 : Prop :=
  ∀ P Q : ℤ, IsCoprime P Q → Q ≠ 0 → P ^ 2 ≠ 0 → P ^ 2 ≠ Q → P ^ 2 ≠ 2 * Q → P ^ 2 ≠ 3 * Q →
    P ^ 2 ≠ 4 * Q → {n : ℕ | IsPowerful (corollariesInProof_509 P Q n)}.Finite

def NumberFieldCondition_60 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], LogarithmicRadicalCondition_3 F → HeightOneSpectrumValuationCondition_3 F

def NumberFieldCondition_48 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], LogarithmicRadicalCondition_3 F → HeightOneSpectrumValuationCondition_2 F

def UniformCondition_18 : Prop := UniformImpl → IsCoprimePrimeConditionCondition_3

def PrimeIsCoprimeCondition_6 : Prop :=
  ∃ C : ℝ, ∀ (k : ℤ) (S : Finset ℕ) (a b c : ℤ), k ≠ 0 → (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 6 ∣ k) →
    (∀ p ∈ S, p.Prime) → 0 < b → IsCoprime a b → (∀ p ∈ b.natAbs.primeFactors, p ∈ S) →
      c ^ 2 = a ^ 3 + k * b ^ 6 →
        log (max |(a : ℝ)| ((b : ℝ) ^ 2)) ≤ C * (log (naturalRadical k.natAbs) + ∑ p ∈ S, log (p : ℝ) + 1)

def CorollariesCondition_695 : Prop := PrimeConditionMaxCondition_2 → PrimeIsCoprimeCondition_6

end Corollaries
