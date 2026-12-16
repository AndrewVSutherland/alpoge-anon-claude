module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.ArithmeticExplicitInequalities
public import P.ExplicitAbcCorollaries.SquarefreeGaps.NcardConditionFactorialCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open Filter Topology

def ArithmeticExplicitInequalities_13 : Prop := ∀ m : ℕ, 1 ≤ m → 1 ≤ sInfSquarefree m ∧ sInfSquarefree m ≤ m

def SquarefreeConditionCondition_5 : Prop := SquarefreeCondition_3 → ArithmeticExplicitInequalities_13

def IccSquarefreeCondition_2 : Prop :=
  ∀ (A : ℝ) (G N : ℕ),
    squarefreeGapMoment A N =
      (∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
          ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ sInfSquarefree m = g}.ncard : ℝ)) / N +
        (∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < sInfSquarefree m, (sInfSquarefree m : ℝ) ^ A) / N

def ArithmeticExplicitInequalities_9 : Prop := RangeCountIccCondition → ArithmeticExplicitInequalities_13 → IccSquarefreeCondition_2

def IccSquarefreeCondition_3 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ G N : ℕ, 1 ≤ G →
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < sInfSquarefree m, (sInfSquarefree m : ℝ) ^ A ≤
      (arithmeticExplicitInequalities_7 c (a + 2) : ℝ) ^ (a + 1) +
        2 ^ (a + 3) * (2 * (arithmeticExplicitInequalities_6 (a + 2) : ℝ)) * N / G

def SquarefreeConditionCondition_6 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, SquarefreeNcardCondition c → SquarefreeCondition_2 → ArithmeticExplicitInequalities_13 → ArithmeticCondition_93 →
    IccSquarefreeCondition_3 c

def RangeFactorialRangeCountCondition (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ j N N' : ℕ, squarefreeGapRate c a j ≤ N →
    squarefreeGapRate c a j ≤ N' → |squarefreeGapMoment A N - squarefreeGapMoment A N'| ≤ 1 / ((j : ℝ) + 1)

def ArithmeticExplicitInequalities_15 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, IccSquarefreeCondition_2 → IccSquarefreeCondition_3 c → SquarefreeNcardCondition_3 → RangeFactorialRangeCountCondition c

def TendstoAtTopCondition_5 : Prop :=
  ∀ (u : ℕ → ℝ) (M : ℕ → ℕ),
    (∀ j N N' : ℕ, M j ≤ N → M j ≤ N' → |u N - u N'| ≤ 1 / ((j : ℝ) + 1)) →
      ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ ∀ j N : ℕ, M j ≤ N → |u N - L| ≤ 1 / ((j : ℝ) + 1)

def ComputableCondition_93 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, Computable₂ c → Computable₂ (squarefreeGapRate c)

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
