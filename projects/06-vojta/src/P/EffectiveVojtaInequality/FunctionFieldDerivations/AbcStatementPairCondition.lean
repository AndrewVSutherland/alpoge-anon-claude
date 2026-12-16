import P.DiophantineApplications.AbcStatementSettings.Pair

namespace Arithmetic.AllDegreesForm
open AbcStatement

def AbcStatementPairCondition_4 : Prop := ∀ (P : AbcStatement.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalConditionMatrixDetCondition m k (f i)) →
  ∀ ε > 0, ∃ (U : P.SubalgebraPairData f) (B : ℕ), ∀ d : ℕ,
    P.NumberFieldFinrankCondition_43 m k U d ε fun L => B * ((1 + Real.log d) ^ B + L / d)

def AbcStatementPairCondition_2 : Prop := ∀ (P : AbcStatement.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalConditionMatrixDetCondition m k (f i)) →
  ∀ ε > 0, ∃ (U : P.SubalgebraPairData f) (C : ℝ), ∀ d : ℕ, P.NumberFieldFinrankCondition_43 m k U d ε fun L => C * (1 + L)

end Arithmetic.AllDegreesForm
