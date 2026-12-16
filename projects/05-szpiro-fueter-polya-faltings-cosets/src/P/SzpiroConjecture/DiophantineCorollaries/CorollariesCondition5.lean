module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
public import P.DiophantineApplications.AbcStatementSettings.Choice

@[expose] public section

namespace Corollaries

open AbcStatement NumberField IsDedekindDomain Module

def NumberFieldFinrankCondition_83 : Prop :=
  ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → c ≤ ht x

def ArithmeticCondition_663 : Prop := Arithmetic.NumberFieldProjectivizationCondition.NumberFieldFinrankCondition_21 → NumberFieldFinrankCondition_83

def NumberFieldFinrankCondition_317 : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def RelativeInequalityAllDegreesAt_4 : Prop := RelativeInequalityAllDegreesAt 1 → NumberFieldFinrankCondition_317

def NumberFieldFinrankCondition_301 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def RelativeInequalityAllDegreesAt_5 : Prop := RelativeInequalityAllDegreesAt 1 → NumberFieldFinrankCondition_301

def NumberFieldHeightOneSpectrum_39 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Finset F) (x : F), (∀ z ∈ s, z ≠ 0) → x ≠ 0 →
    x ≠ 1 → (∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) →
      ∃ z ∈ s, v.valuation F z ≠ 1) →
    logarithmicRadical x ≤ 2 * ∑ z ∈ s, ht z

def NumberFieldFinrankCondition_343 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def ArithmeticRelativeInequalityAll : Prop :=
  NumberFieldHeightOneSpectrum_39 → Arithmetic.NumberFieldProjectivizationCondition.NumberFieldFinrankCondition_15 → NumberFieldFinrankCondition_83 → RelativeInequalityAllDegreesAt 1 → NumberFieldFinrankCondition_343

def NumberFieldAlgebraMapCondition_6 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] (z : K),
    ht (algebraMap K F z) = ht z

def CorollariesCondition_658 : Prop := NumberFieldAlgebraMapCondition_6 → NumberFieldFinrankCondition_343 → NumberFieldFinrankCondition_301

def CorollariesCondition_652 : Prop := NumberFieldFinrankCondition_343 → NumberFieldFinrankCondition_317

end Corollaries
