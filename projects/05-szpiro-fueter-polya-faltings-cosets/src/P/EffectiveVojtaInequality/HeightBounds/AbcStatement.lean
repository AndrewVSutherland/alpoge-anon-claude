import P.EffectiveVojtaInequality.HeightBounds.TaylorExpansion
import P.EffectiveVojtaInequality.HeightBounds.GateMono

namespace Arithmetic

theorem abcStatementPairCondition_3 : AbcStatement.PairCondition_3 := V.UltrafilterLogDerivatives.abcStatementPairCondition (V.evalDistinctElim.mono (Set.subset_univ _))

theorem abcStatement_8 : AbcStatement.SharpInequalityAtCondition := V.PairForm.uniformCondition.2 abcStatementPairCondition_3

end Arithmetic
