module
public import P.AbcPolynomialMethod.AbcStatements.SzpiroIndex
public import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def NaturalInequalityAtCondition_11 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → CorollariesCondition_69 (maxSzpiroIndex_3 K)

def NaturalInequalityAtCondition_9 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → MaxCondition_9 (maxSzpiroIndex_2 K)

def NaturalInequalityAtCondition_3 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → WeierstrassCurveIsGloballyMinimal_6 (maxSzpiroIndex K)

def NaturalInequalityAtCondition_7 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → WeierstrassCurveIsGloballyMinimal_16 (maxSzpiroIndex K)

def NaturalInequalityAtCondition_12 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    WeierstrassCurveIsGloballyMinimal_18 (corollariesInProof_53 K)

def NaturalInequalityAtCondition_6 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → WeierstrassCurveIsGloballyMinimal_13 (maxInProof_27 K)

def NaturalInequalityAtCondition_4 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → WeierstrassCurveIsGloballyMinimal_7 (maxInProof_19 K)

def NaturalInequalityAtCondition_10 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    WeierstrassCurveIsGloballyMinimal_17 (corollariesInProof_62 K)

def ComputableCondition_80 : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (maxSzpiroIndex_3 K) ∧ Computable (maxSzpiroIndex_2 K) ∧ Computable (maxSzpiroIndex K) ∧
      Computable (corollariesInProof_53 K) ∧ Computable (maxInProof_27 K) ∧
      Computable (maxInProof_19 K) ∧ Computable (corollariesInProof_62 K)

def RelativeInequalityAtCondition_6 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, RelativeInequalityAt d (1 / ((t : ℝ) + 1)) (A d t)) →
    NumberFieldFinrankCondition_169 (szpiroIndexInProof A) ∧ NumberFieldFinrankCondition_153 (szpiroIndexInProof A)

def SharpInequalityAtSzpiroFieldSharp : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, SharpInequalityAt d (1 / ((t : ℝ) + 1)) (C d t)) →
    SzpiroFieldSharpWith (szpiroFieldSharpConst C) ∧ JInvariantHeightFieldSharpWith (szpiroFieldSharpConst C)

def RelativeInequalityAtCondition_5 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, RelativeInequalityAt d (1 / ((t : ℝ) + 1)) (A d t)) →
    NumberFieldFinrankCondition_87 (szpiroIndexInProof A) ∧ NumberFieldFinrankCondition_110 (corollariesInProof_40 A)

def SharpInequalityAtGeneralisedSzpiro : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, SharpInequalityAt d (1 / ((t : ℝ) + 1)) (C d t)) →
    GeneralisedSzpiroFieldSharpWith (szpiroFieldSharpConst C) ∧
      NumberFieldFinrankCondition_91 (corollariesInProof_37 C)

def RelativeInequalityAtCondition_7 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, RelativeInequalityAt d (1 / ((t : ℝ) + 1)) (A d t)) →
    NumberFieldFinrankCondition_146 (szpiroIndexInProof_2 A)

def ComputableSzpiroFieldSharpConst : Prop :=
  ∀ A : ℕ → ℕ → ℕ, Computable₂ A →
    Computable₂ (szpiroIndexInProof A) ∧ Computable₂ (szpiroFieldSharpConst A) ∧
      Computable₂ (corollariesInProof_40 A) ∧ Computable₂ (corollariesInProof_37 A) ∧
      Computable (szpiroIndexInProof_2 A)

def CorollariesCondition_94 : Prop := NaturalInequalityAtCondition_2 → MaxConditionCondition_2 → NaturalInequalityAtCondition_11

def CorollariesCondition_55 : Prop := NaturalInequalityAtCondition_2 → CorollariesCondition_15 → NaturalInequalityAtCondition_9

def CorollariesCondition_88 : Prop :=
  NaturalInequalityAtCondition_2 → CorollariesCondition_15 → WeierstrassCurveIsGloballyMinimal_2 → CorollariesCondition_19 → NaturalInequalityAtCondition_3

def CorollariesCondition_76 : Prop := NaturalInequalityAtCondition_3 → NaturalInequalityAtCondition_7 ∧ NaturalInequalityAtCondition_12

def CorollariesCondition_96 : Prop := NaturalInequalityAtWeierstrass_3 → NaturalInequalityAtCondition_6

def NaturalInequalityAtCondition_8 : Prop :=
  WeierstrassCurveMaxCondition → WeierstrassCurvePeriodPairCondition_3 →
    (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → WeierstrassCurveIsGloballyMinimal_4 ε K) → NaturalInequalityAtCondition_4

def DivisorsCardCondition_8 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → (n.divisors.card : ℝ) ≤ ((2 * k) ^ 2 ^ k : ℕ) * (n : ℝ) ^ (1 / (k : ℝ))

def CorollariesCondition_89 : Prop :=
  DivisorsCardCondition_8 → NaturalInequalityAtCondition_3 → NaturalInequalityAtCondition_10

def CorollariesCondition_54 : Prop :=
  RelativeInequalityAtCondition → NumberFieldHeightOneSpectrum_5 → NumberFieldWeierstrassCurveCondition_9 → NumberFieldWeierstrassCurveCondition_10 → RelativeInequalityAtCondition_6

def CorollariesCondition_52 : Prop :=
  SharpInequalityAtCondition_2 → NumberFieldHeightOneSpectrum_5 → NumberFieldWeierstrassCurveCondition_9 → NumberFieldWeierstrassCurveCondition_10 → SharpInequalityAtSzpiroFieldSharp

def CorollariesCondition_95 : Prop := NumberFieldWeierstrassCurveCondition_15 → NumberFieldWeierstrassCurveCondition_22 → RelativeInequalityAtCondition_5

def CorollariesCondition_81 : Prop :=
  NumberFieldWeierstrassCurveCondition_15 → NumberFieldWeierstrassCurveCondition_22 → SharpInequalityAtGeneralisedSzpiro

def SzpiroIndexCondition : Prop :=
  ∀ A : ℕ → ℕ → ℕ, NumberFieldFinrankCondition_153 (szpiroIndexInProof A) → NumberFieldFinrankCondition_146 (szpiroIndexInProof_2 A)

def CorollariesCondition_233 : Prop :=
  (∀ C : ℕ → ℕ, WeierstrassCurveIsGloballyMinimal_6 C → WeierstrassCurveIsGloballyMinimal_3) ∧ (∀ C : ℕ → ℕ, WeierstrassCurveIsGloballyMinimal_16 C → WeierstrassCurveIsGloballyMinimal_19) ∧
    (∀ C : ℕ → ℕ, WeierstrassCurveIsGloballyMinimal_13 C → WeierstrassCurveIsGloballyMinimal_5) ∧
    (∀ A : ℕ → ℕ → ℕ, NumberFieldFinrankCondition_169 A → NumberFieldFinrankCondition_159) ∧
    (∀ A : ℕ → ℕ → ℕ, NumberFieldFinrankCondition_110 A → NumberFieldFinrankCondition_137)

end Corollaries
