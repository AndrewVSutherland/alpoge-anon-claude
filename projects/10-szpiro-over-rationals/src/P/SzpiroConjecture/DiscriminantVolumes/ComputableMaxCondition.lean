module
public import P.SzpiroConjecture.DiscriminantVolumes.QualitativeNaturalAbcCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

open AbcStatement

def NatAbsCoprimeCondition : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → negCubicDiscr A B ≠ 0 →
    0 < (natAbsInProof_7 A B).1 ∧ 0 < (natAbsInProof_7 A B).2 ∧
    (natAbsInProof_7 A B).1.Coprime (natAbsInProof_7 A B).2 ∧
    ((natAbsInProof_7 A B).1 + (natAbsInProof_7 A B).2) * gcdNatAbs A B =
      max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (negCubicDiscr A B).natAbs ∧
    (natAbsInProof_7 A B).1 * (natAbsInProof_7 A B).2 * ((natAbsInProof_7 A B).1 + (natAbsInProof_7 A B).2) *
      gcdNatAbs A B ^ 3 = 4 * A.natAbs ^ 3 * (27 * B.natAbs ^ 2) * (negCubicDiscr A B).natAbs

def PrimeConditionNaturalRadical_2 : Prop :=
  ∀ A B : ℤ, PrimeCondition A B → A ≠ 0 → B ≠ 0 → negCubicDiscr A B ≠ 0 →
    naturalRadical ((natAbsInProof_7 A B).1 * (natAbsInProof_7 A B).2 * ((natAbsInProof_7 A B).1 + (natAbsInProof_7 A B).2)) *
        gcdNatAbs A B * gcdNatAbs_2 A B ≤
      corollariesInProof_10 * natAbsPrimeFactors_2 A B * A.natAbs * B.natAbs

def CorollariesCondition_133 : Prop := NatAbsCoprimeCondition → PrimeConditionNaturalRadical_2

def PrimeConditionNaturalRadical : Prop :=
  ∀ A B : ℤ, PrimeCondition A B → A ≠ 0 → B ≠ 0 → negCubicDiscr A B ≠ 0 →
    (naturalRadical ((natAbsInProof_7 A B).1 * (natAbsInProof_7 A B).2 * ((natAbsInProof_7 A B).1 + (natAbsInProof_7 A B).2)) :
        ℝ) * gcdNatAbs_2 A B ≤
      corollariesInProof_10 * natAbsPrimeFactors_2 A B * (((natAbsInProof_7 A B).1 + (natAbsInProof_7 A B).2 : ℕ) : ℝ) *
        (integralExistsLift A B : ℝ) ^ (-(1 : ℝ) / 6) ∧
    (natAbsInProof_7 A B).1 + (natAbsInProof_7 A B).2 ≤ 31 * integralExistsLift A B

def CorollariesCondition_193 : Prop := NatAbsCoprimeCondition → PrimeConditionNaturalRadical_2 → PrimeConditionNaturalRadical

def CoprimeNaturalRadicalCondition_2 (K : ℕ → ℕ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (naturalRadical (a * b * (a + b)) : ℝ) ≤ L * ((a + b : ℕ) : ℝ) ^ ((5 : ℝ) / 6) →
    ((a + b : ℕ) : ℝ) ≤ (K 34 : ℝ) ^ 7 * L ^ 8

def CorollariesCondition_189 : Prop := ∀ K : ℕ → ℕ, NumberFieldFinrankCondition_22 K → CoprimeNaturalRadicalCondition_2 K

def MvPolynomialTotalDegreeCondition_19 : Prop :=
  ∀ (a b s : ℕ) (F : Finset (ℤ × ℤ)),
    (∀ q ∈ F, PrimeCondition q.1 q.2 ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ negCubicDiscr q.1 q.2 ≠ 0 ∧
      natAbsInProof_7 q.1 q.2 = (a, b) ∧ gcdNatAbs_2 q.1 q.2 = s) →
    F.card ≤ 6 * 2 ^ (6 * a * b * (a + b)).primeFactors.card

def CorollariesCondition_155 : Prop := NatAbsCoprimeCondition → MvPolynomialTotalDegreeCondition_19

def PrimeFactorsCardCondition : Prop :=
  ∀ n m : ℕ, 1 ≤ m →
    (2 : ℝ) ^ m.primeFactors.card ≤ arithmeticExplicitInequalities_3 n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def CardMaxCondition_2 (K C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ s : ℕ, 1 ≤ s → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, PrimeConditionCondition X Z q.1 q.2 ∧ gcdNatAbs_2 q.1 q.2 = s) →
    (S.card : ℝ) ≤
      maxInProof_39 K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s

def CorollariesCondition_208 : Prop :=
  PrimeConditionNaturalRadical → MvPolynomialTotalDegreeCondition_19 → PrimeFactorsCardCondition → ∀ K C : ℕ → ℕ, NumberFieldFinrankCondition_22 K →
    CoprimeNaturalRadicalCondition_2 K → CoprimeNaturalRadicalCondition C → CardMaxCondition_2 K C

def MaxCondition_31 : Prop :=
  PrimeConditionNaturalRadical → ∀ K C : ℕ → ℕ, CoprimeNaturalRadicalCondition_2 K → CardMaxCondition_2 K C →
    CardCondition_20 (maxInProof_21 K C)

def PrimeConditionCardCondition_2 : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, PrimeCondition q.1 q.2 ∧ (q.1 = 0 ∨ q.2 = 0) ∧ negCubicDiscr q.1 q.2 ≠ 0 ∧
      (natAbsPrimeFactors_2 q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ corollariesInProof_21 n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))

def CorollariesCondition_175 : Prop := PrimeFactorsCardCondition → PrimeConditionCardCondition_2

def CardCondition_26 : Prop :=
  ∀ Z : ℝ, 1 ≤ Z → ∀ S : Finset (ℤ × ℤ), (∀ q ∈ S, (integralExistsLift q.1 q.2 : ℝ) ≤ Z) →
    (S.card : ℝ) ≤ 9 * Z ^ ((5 : ℝ) / 6)

def CardConditionCondition_25 : Prop :=
  ∀ C : ℕ → ℕ, CardCondition_20 C → PrimeConditionCardCondition_2 → CardCondition_26 → PrimeConditionCardCondition (allDegreesFormRange C)

def MaxNumCondition : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → maxNumInProof_2 A B ≤ 6912 * integralExistsLift A B

def CardConditionCorollariesCondition : Prop :=
  ∀ C₁ C₂ : ℕ → ℕ, CardCondition_20 C₁ → PrimeConditionCardCondition C₂ → MaxNumCondition →
    PrimeConditionMaxNumCondition (corollariesInProof_78 C₁ C₂)

def ComputableMaxCondition : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (maxInProof_21 K C) ∧ Computable (allDegreesFormRange (maxInProof_21 K C)) ∧
    Computable (corollariesInProof_78 (maxInProof_21 K C) (allDegreesFormRange (maxInProof_21 K C))) ∧
    Computable (corollariesInProof_56 (maxInProof_21 K C))

end Corollaries.ConductorCountBounds
