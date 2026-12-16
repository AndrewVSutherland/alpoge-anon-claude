module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticCondition
public import P.DiophantineApplications.AbcStatementSettings.NoVanishingSubsum

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries

def arithmeticExplicitInequalities_16 (k κ C : ℕ) : ℕ := k + 4 * κ + C + 8

def ArithmeticExplicitInequalities_5 (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def CoprimeCondition_5 : Prop :=
  ∀ N x y z : ℕ, 1 ≤ N → 0 < x → 0 < y → x ^ N + y ^ N = z ^ N →
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ X.Coprime Y ∧ X ^ N + Y ^ N = Z ^ N

def CoprimeCondition_3 : Prop :=
  ∀ K : ℕ → ℕ, NaturalInequalityAtCondition K → ∀ N X Y Z : ℕ, 0 < X → 0 < Y → X.Coprime Y →
    X ^ N + Y ^ N = Z ^ N → K 0 + 7 ≤ N → False

def ArithmeticExplicitInequalities_7 : Prop :=
  ∀ N a b a' b' : ℕ, 1 ≤ N → 0 < a → 0 < b → 0 < a' → 0 < b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N →
    ∃ g A B A' B' : ℕ, 0 < g ∧ a = g * A ∧ b = g * B ∧ a' = g * A' ∧ b' = g * B' ∧
      (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) ∧ A ^ N + B ^ N = A' ^ N + B' ^ N

def UnivConditionCondition_2 : Prop :=
  ∀ N A B A' B' : ℕ, 1 ≤ N → 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' → A ≠ B' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    NoVanishingSubsum ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N]

def UnivGcdCondition_13 : Prop :=
  ∀ N A B A' B' : ℕ, (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1

def UnivGcdCondition_10 : Prop :=
  ∀ κ C : ℕ, UnivGcdCondition_3 4 κ C → ∀ N A B A' B' : ℕ, 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1 →
    NoVanishingSubsum ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] →
    4 * κ + C + 1 ≤ N → False

def CoprimeConditionCondition_2 : Prop :=
  CoprimeCondition_5 → CoprimeCondition_3 → ArithmeticExplicitInequalities_7 → UnivConditionCondition_2 →
    UnivGcdCondition_13 → UnivGcdCondition_10 →
    ∀ (K : ℕ → ℕ) (κ C : ℕ), NaturalInequalityAtCondition K → UnivGcdCondition_3 4 κ C →
      ArithmeticExplicitInequalities_5 (arithmeticExplicitInequalities_16 (K 0) κ C)

def ComputableCondition_118 : Prop :=
  Computable fun p : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_16 p.1 p.2.1 p.2.2

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
