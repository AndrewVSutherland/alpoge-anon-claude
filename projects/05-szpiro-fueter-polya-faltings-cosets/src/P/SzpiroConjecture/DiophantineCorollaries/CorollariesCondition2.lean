module
public import P.SzpiroConjecture.DiophantineCorollaries.ComputableCondition
public import P.SzpiroConjecture.DiophantineCorollaries.CorollariesCondition5

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Module Height

def NumberFieldFinrankCondition_345 (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) →
      IntermediateField.adjoin ℚ S = ⊤ → Real.log |(discr F : ℝ)| ≤ C d * J

def NumberFieldFinrankCondition_294 (g : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → 1 / (g d : ℝ) ≤ ht x

def NumberFieldFinrankCondition_313 (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C d * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def AsymptoticFermatCoeffBound (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C d * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def AsymptoticFermatBound (N : ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, N d ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def rangeInProof_21 (B : ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1)

def rangeInProof_50 (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ e ∈ Finset.range (d + 1), (A e 0 + C e)

def rangeInProof_57 (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  2 * (5 + rangeInProof_50 A C d + rangeInProof_50 A C d * rangeInProof_50 A C d * d)

def fermatExponentBound (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ) (d : ℕ) : ℕ :=
  rangeInProof_57 A C d * g d + rangeInProof_57 A C d + 1

def RangeCondition_12 : Prop := NumberFieldFinrankCondition_294 (rangeInProof_21 corollariesInProof_41)

def RelativeInequalityAtRangeCondition_2 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), (∀ d n : ℕ, RelativeInequalityAt d (1 / (n + 1)) (A d n)) →
    NumberFieldFinrankCondition_345 C →
      AsymptoticFermatCoeffBound (fermatExponentBound A C (rangeInProof_21 corollariesInProof_41))

def RelativeInequalityAtRangeCondition : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), (∀ d n : ℕ, RelativeInequalityAt d (1 / (n + 1)) (A d n)) →
    NumberFieldFinrankCondition_345 C →
      AsymptoticFermatBound (fermatExponentBound A C (rangeInProof_21 corollariesInProof_41))

def ComputableRangeCondition_3 : Prop :=
  Computable (rangeInProof_21 corollariesInProof_41) ∧
    ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Computable₂ A → Computable C →
      Computable (fermatExponentBound A C (rangeInProof_21 corollariesInProof_41))

def RangeCondition_13 : Prop :=
  ∀ B : ℕ → ℕ → ℕ, NumberFieldFinrankCondition_99 B → NumberFieldFinrankCondition_294 (rangeInProof_21 B)

def RelativeInequalityAtRangeCondition_3 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ), (∀ d, 0 < g d) → NumberFieldHeightOneSpectrum_39 →
    NumberFieldFinrankCondition_345 C → NumberFieldFinrankCondition_294 g → (∀ d n : ℕ, RelativeInequalityAt d (1 / (n + 1)) (A d n)) →
      NumberFieldFinrankCondition_313 (fermatExponentBound A C g)

def CorollariesCondition_126 : Prop :=
  ∀ C : ℕ → ℕ, NumberFieldAlgebraMapCondition_6 → NumberFieldFinrankCondition_313 C → AsymptoticFermatCoeffBound C

def CorollariesCondition_97 : Prop :=
  ∀ C : ℕ → ℕ, NumberFieldFinrankCondition_313 C → AsymptoticFermatBound C

end Corollaries
