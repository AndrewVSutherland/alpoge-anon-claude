import P.AbcPolynomialMethod.AllDegreesAbc.RenameElimInr

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework MvPolynomial NumberField modularFormCard

def NumberFieldFractionalIdealCondition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExp_3 F * N w ≤ w u ∧ w u ≤ 3 * finrankExp_3 F * N w

def NumberFieldExpCondition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ InfinitePlaceFinrankExpCondition (u * v) (Real.exp (normFinrank u))

def NumberFieldHouseCondition_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ finrankExp_3 F * c → InfinitePlaceFinrankExpCondition x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * finrankExp_3 F * c ∧
    Real.log (finrankExp_3 F * c) ≤ normFinrank x ∧ normFinrank x ≤ Real.log (3 * finrankExp_3 F * c)

def NumberFieldHouseCondition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ normFinrank u ≤ normFinrank U ∧
    varLocalHeight U ≤ varLocalHeight u + Real.log (9 * finrankExp_3 F) ∧ varLocalHeight V ≤ varLocalHeight u + Real.log (9 * finrankExp_3 F) ∧
    varLocalHeight M ≤ Real.log (9 * finrankExp_3 F ^ 2) ∧ normFinrank M ≤ Real.log (9 * finrankExp_3 F ^ 2)

def NumberFieldLogCondition_25 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    sizeMvPolynomial (arithmeticAllDegreesForm_9 B k) F ≤ J →
    2 ≤ finrankExp_3 F ∧ 0 < J ∧ sizeMvPolynomial (B (arithmeticAllDegreesForm_12 k)) F ≤ 2 * J ∧
    (B (arithmeticAllDegreesForm_12 k) : ℝ) * Real.log (9 * finrankExp_3 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * finrankExp_3 F ^ 2) ≤ J ∧ Real.log (9 * finrankExp_3 F) ≤ J / 4

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
