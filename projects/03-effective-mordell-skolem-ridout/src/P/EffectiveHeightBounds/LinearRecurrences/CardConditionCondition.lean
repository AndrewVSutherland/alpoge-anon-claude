module
public import P.EffectiveHeightBounds.FormHeights.ComputableConditionCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def formHeightInProof {K : Type} [Field K] [NumberField K] (a : K) : ℝ := formHeight ![a]

def arithmeticRoth_134 {K : Type} [Field K] [NumberField K] (u w : K) : ℝ := logRadical ![1, u, w]

def finitePlaceLog_8 {K : Type} [Field K] [NumberField K] (a : K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) /
    (Module.finrank ℚ K : ℝ)

def rangeSup_12 (A : ℕ → ℕ → ℕ → ℕ) (d k : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def NumberFieldFormHeightCondition_10 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (a : K),
    formHeightInProof a = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ)) ∧
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
    affineHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ)

def NumberFieldFormHeightCondition_15 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b : K),
    formHeightInProof (a * b) ≤ formHeightInProof a + formHeightInProof b ∧
      formHeightInProof (a + b) ≤ formHeightInProof a + formHeightInProof b + Real.log 2

def NumberFieldFormHeightCondition_12 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K) (i : ℤ), formHeightInProof (a ^ i) = |(i : ℝ)| * formHeightInProof a

def NumberFieldFormHeightCondition_14 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 →
    formHeightInProof (x i / x j) ≤ affineHeight x

def NumberFieldFormHeightCondition_13 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : K), a ≠ 0 → finitePlaceLog_8 a ≤ 2 * formHeightInProof a

def ArithmeticRothCondition_57 : Prop := NumberFieldFormHeightCondition_15 ∧ NumberFieldFormHeightCondition_12 ∧ NumberFieldFormHeightCondition_14 ∧ NumberFieldFormHeightCondition_13

def ArithmeticRothCondition_52 : Prop := NumberFieldFormHeightCondition_10 → NumberFieldFormHeightCondition_15
def ArithmeticRothCondition_49 : Prop := NumberFieldFormHeightCondition_10 → NumberFieldFormHeightCondition_12
def ArithmeticRothCondition_55 : Prop := NumberFieldFormHeightCondition_10 → NumberFieldFormHeightCondition_14
def ArithmeticRothCondition_54 : Prop := NumberFieldFormHeightCondition_10 → NumberFieldFormHeightCondition_13

def ComputableConditionCondition_26 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ManyTermAbcWith A → NumberFieldFinrankCondition_266 A

def CardConditionCondition_41 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, NumberFieldFormHeightCondition_3 → CardCondition_42 → ComputableConditionCondition_26 A

end Arithmetic.Roth.Subspace
