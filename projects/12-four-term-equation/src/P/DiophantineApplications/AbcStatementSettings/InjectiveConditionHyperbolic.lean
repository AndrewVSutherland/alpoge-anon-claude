module
public import P.DiophantineApplications.AbcStatementSettings.Hyperbolic

@[expose] public section

noncomputable section

namespace Arithmetic.SuperellipticCurves

open NumberField Module Polynomial

def FinrankSplittingFieldCondition : Prop :=
  ∀ (F : Type) [Field F] (f : F[X]), finrank F f.SplittingField ≤ f.natDegree.factorial

def InjectiveAevalIdentityCondition_2 : Prop :=
  ∀ (L : Type) [Field L] (k : ℕ) (a : Fin (k + 2) → L), Function.Injective a →
    ∃ ρ : Fin (k + 1) → L, InjectiveAevalIdentityCondition ρ ∧ ∃ c : L, c ≠ 0 ∧
      ∀ x : L, ∏ i, (x - a i) = c * aevalIdentity_39 ρ ((x - a 0) / (a 1 - a 0))

def InjectiveCondition_8 : Prop :=
  ∀ (L : Type) [Field L] (m : ℕ) (a : Fin (m + 1) → L), Function.Injective a →
    ∃ b : Fin m → L, Function.Injective b ∧ ∃ c : L, c ≠ 0 ∧ ∀ x : L, x ≠ a 0 →
      (∏ i, (x - a i)) * (x - a 0)⁻¹ ^ (m + 1) = c * ∏ j, ((x - a 0)⁻¹ - b j)

def InjectiveConditionHyperbolic : Prop :=
  FinrankSplittingFieldCondition → InjectiveAevalIdentityCondition_2 → InjectiveCondition_8 → (∀ N k e : ℕ, HyperbolicImpl N (k + 2) → ArithmeticCondition N k e) →
    HyperbolicConditionNumberField

end Arithmetic.SuperellipticCurves
