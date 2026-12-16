module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.LamBound2
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.CastToBlocks
public import P.FaltingsHeightBounds.SiegelReduction.MinLtMin
public import P.FaltingsHeightBounds.SiegelReduction.TupleSortSucc
public import P.FaltingsHeightBounds.SiegelReduction.EqZeroOrPosOneMem

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem arithmeticAbelianHeights_112 : MatrixSiegelCondition_8 :=
  minLtMin_2 castToBlocks_2 tupleSortSucc
    eqZeroOrPosOneMem

theorem arithmeticAbelianHeights_105 : MvPolynomialFrameCondition :=
  arithmeticAbelianHeights_230 castToBlocks_2 arithmeticAbelianHeights_112

end Arithmetic.AbelianHeights
