import P.DiophantineApplications.AbcStatementSettings.Pair

namespace Arithmetic.LeadInlCarrier
open AbcStatement

def PairCondition_9 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalConditionMatrixDetCondition m k (f i)) →
  ∀ ε > 0, ∃ (U : P.SubalgebraPairData f) (B : ℝ), ∀ d, ∃ C : ℝ, P.NumberFieldFinrankCondition_43 m k U d ε fun L => B * (L / d) + C

end Arithmetic.LeadInlCarrier
