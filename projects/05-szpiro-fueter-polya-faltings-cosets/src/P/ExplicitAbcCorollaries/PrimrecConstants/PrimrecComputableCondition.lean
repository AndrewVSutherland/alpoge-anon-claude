module
public import P.ExplicitAbcCorollaries.PrimrecConstants.RangeCardCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries

open scoped Nat

def FactorialConditionCondition_10 : Prop :=
  NaturalRadicalCondition_3 → LogFactorialCondition_2 → ∀ K₀ : ℕ, FactorialCondition_3 1 K₀ →
    NatAbsLogCondition (arithmeticExplicitInequalities_8 K₀)

def ArithmeticExplicitInequalities_6 : Prop :=
  NaturalRadicalCondition_3 → ∀ K₀ : ℕ, CorollariesCondition_47 1 K₀ →
    NatAbsCondition_3 (arithmeticExplicitInequalities_10 K₀)

def CardCondition_31 : Prop :=
  ∀ (D : Finset ℕ) (t : ℕ → ℤ) (y : ℤ),
    y ^ 2 * |∏ d ∈ D, (y + t d) - y ^ D.card - (∑ d ∈ D, t d) * y ^ (D.card - 1)| ≤
      (∏ d ∈ D, (1 + |t d|)) * |y| ^ D.card

def ArithmeticExplicitInequalities_10 : Prop :=
  ∀ A B n : ℕ, 1 ≤ A → 1 ≤ B → 4 * A * B ^ 2 ≤ n → A * B ^ n < n !

def CardConditionFactorialCondition_2 : Prop :=
  FactorialNatAbsCondition → CardCondition_31 → ArithmeticExplicitInequalities_10 → ∀ K : ℕ → ℕ,
    (∀ k : ℕ, 2 ≤ k → FactorialCondition_5 (1 / (((k - 1 : ℕ) : ℝ) + 1)) (K (k - 1))) →
      RangeCardCondition K

def CardConditionRangeCondition : Prop :=
  ∀ K : ℕ → ℕ, RangeCardCondition K → CardCondition_25 (rangeInProof_20 K)

def PrimrecCondition_4 : Prop :=
  Primrec₂ arithmeticExplicitInequalities_8 ∧
    Primrec (fun p : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_10 p.1 p.2.1 p.2.2)

def PrimrecComputableCondition_2 : Prop :=
  Primrec (fun p : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_19 p.1 p.2.1 p.2.2) ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (rangeInProof_20 K)

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
