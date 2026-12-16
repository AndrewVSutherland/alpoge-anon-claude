import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
import P.DiophantineApplications.AbcStatementSettings.Pair

namespace ExplicitBounds

open AbcStatement

theorem pairCondition_10 (h : PairCondition_4) : PairCondition_2 :=
  fun P m k N f hf d ε hε =>
    let ⟨U, hU⟩ := h P m k N f hf ε hε
    let ⟨C, hC⟩ := hU d
    ⟨U, C, hC⟩

end ExplicitBounds
