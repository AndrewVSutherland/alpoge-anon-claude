module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.CastToBlocks
public import P.FaltingsHeightBounds.SiegelReduction.TupleSortSucc
public import P.FaltingsHeightBounds.SiegelReduction.EqZeroOrPosOneMem
public import P.FaltingsHeightBounds.SiegelReduction.MinLtMin
public import P.FaltingsHeightBounds.SiegelReduction.DifferentiableExpTsumCongr
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.IdxUnitAddTorus
public import P.FaltingsHeightBounds.SiegelReduction.TsumMulTsumOfSummableNormToFun
public import P.FaltingsHeightBounds.SiegelReduction.HgeomExpPos
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights3
public import P.FaltingsHeightBounds.SiegelReduction.ToBlocksCast
public import P.FaltingsHeightBounds.SiegelReduction.MaxLtOfLtOfLe
public import P.FaltingsHeightBounds.SiegelReduction.IsPrimeGinj
public import P.FaltingsHeightBounds.SiegelReduction.HliftZeroLocus
public import P.FaltingsHeightBounds.SiegelReduction.EvalMvPolynomial
public import P.FaltingsHeightBounds.SiegelReduction.HdiffHbound
public import P.FaltingsHeightBounds.SiegelReduction.HconnReplace
public import P.FaltingsHeightBounds.SiegelReduction.HpresHdisc
public import P.FaltingsHeightBounds.SiegelReduction.HspanEqZeroOrPos
public import P.FaltingsHeightBounds.SiegelReduction.SumBoundCard
public import P.FaltingsHeightBounds.SiegelReduction.ExpTsumNonneg2
public import P.FaltingsHeightBounds.SiegelReduction.EqZeroOrPosSubsingleton
public import P.FaltingsHeightBounds.SiegelReduction.MaxDvdMulRight
public import P.FaltingsHeightBounds.SiegelReduction.ExpTsumNonneg
public import P.FaltingsHeightBounds.SiegelReduction.HtransHsmooth
public import P.FaltingsHeightBounds.SiegelReduction.MvPolynomialSubmodule
public import P.FaltingsHeightBounds.SiegelReduction.HprimeHclosed
public import P.FaltingsHeightBounds.SiegelReduction.PosDefPosDef
public import P.FaltingsHeightBounds.SiegelReduction.SelUniv
public import P.FaltingsHeightBounds.SiegelReduction.TwoPosLeOfDvd
public import P.FaltingsHeightBounds.SiegelReduction.HEvenTwoPos
public import P.FaltingsHeightBounds.SiegelReduction.TwoPosLeOfDvd2
public import P.FaltingsHeightBounds.SiegelReduction.SumBoundCard2
public import P.FaltingsHeightBounds.SiegelReduction.LtOfLtOfLeSuccPos
public import P.FaltingsHeightBounds.SiegelReduction.MaxDvdTrans2
public import P.FaltingsHeightBounds.SiegelReduction.MaxDvdTrans
public import P.FaltingsHeightBounds.SiegelReduction.MatrixSiegel
public import P.FaltingsHeightBounds.SiegelReduction.HprimeHclosed2
public import P.FaltingsHeightBounds.SiegelReduction.SumBoundCard3
public import P.FaltingsHeightBounds.SiegelReduction.MvPolynomialFrame
public import P.FaltingsHeightBounds.SiegelReduction.MaxLeMaxRight
public import P.FaltingsHeightBounds.SiegelReduction.LeOfDvdXMembership
public import P.FaltingsHeightBounds.SiegelReduction.MulPosDvdTrans
public import P.FaltingsHeightBounds.SiegelReduction.DvdTransDvdMulRight
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights2
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights8
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights9
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem arithmeticAbelianHeights_111 : MatrixSiegelCondition_111 :=
  arithmeticAbelianHeights_180 castToBlocks_2 tupleSortSucc
    eqZeroOrPosOneMem minLtMin_2 differentiableExpTsumCongr haNe
    tsumMulTsumOfSummableNormToFun hgeomExpPos arithmeticAbelianHeights_208
    toBlocksCast_2 maxLtOfLtOfLe

theorem arithmeticAbelianHeights_86 : MatrixSiegelCondition_16 :=
  arithmeticAbelianHeights_114 castToBlocks_2 tupleSortSucc
    eqZeroOrPosOneMem minLtMin_2 differentiableExpTsumCongr haNe
    lamBoundAlgebraMap hspanEqZeroOrPos sumBoundCard_2
    expTsumNonneg_4 eqZeroOrPosSubsingleton
    maxDvdMulRight

theorem selUniv : MatrixSiegelCondition_2 :=
  arithmeticAbelianHeights_148 posDefPosDef selUniv_2

theorem htransHsmoothHdiffHbound (argumentInProof : MvPolynomialAevalCondition_12) : ZeroLocusEvalCondition_2 :=
  arithmeticAbelianHeights_206 castToBlocks_2 tupleSortSucc
    eqZeroOrPosOneMem minLtMin_2 differentiableExpTsumCongr haNe
    lamBoundAlgebraMap hspanEqZeroOrPos sumBoundCard_2
    expTsumNonneg_4 eqZeroOrPosSubsingleton
    maxDvdMulRight expTsumNonneg htransHsmooth
    mvPolynomialSubmodule_3 argumentInProof isPrimeGinj hliftZeroLocus
    evalMvPolynomial_2 hdiffHbound hconnReplace
    hpresHdisc hprimeHclosed_2

theorem matrixSiegelHdiffHbound (argumentInProof_34 : MvPolynomialAevalCondition_15) : ZeroLocusEvalCondition :=
  arithmeticAbelianHeights_182 castToBlocks_2 tupleSortSucc
    eqZeroOrPosOneMem minLtMin_2 differentiableExpTsumCongr haNe
    lamBoundAlgebraMap hspanEqZeroOrPos sumBoundCard_2
    expTsumNonneg_4 eqZeroOrPosSubsingleton
    maxDvdMulRight expTsumNonneg posDefPosDef
    sumBoundCard ltOfLtOfLeSuccPos maxDvdTrans
    maxDvdTrans_2 matrixSiegel_5 argumentInProof_34
    isPrimeGinj hliftZeroLocus
    evalMvPolynomial_2 hdiffHbound hconnReplace
    hpresHdisc hprimeHclosed_3

theorem hdiffHboundHconnReplace (numInProof_5 : MvPolynomialFrameCondition) (argumentInProof_8 : SymplecticGroupToEmbeddingCondition_2) :
    ZeroLocusEvalCondition_4 :=
  arithmeticAbelianHeights_185 castToBlocks_2 tupleSortSucc
    eqZeroOrPosOneMem minLtMin_2 differentiableExpTsumCongr haNe
    lamBoundAlgebraMap hspanEqZeroOrPos sumBoundCard_2
    expTsumNonneg_4 eqZeroOrPosSubsingleton
    maxDvdMulRight expTsumNonneg sumBoundCard_3 argumentInProof_8
    leOfDvdXMembership mvPolynomialFrame_2 numInProof_5 maxLeMaxRight_4
    isPrimeGinj hliftZeroLocus
    evalMvPolynomial_2 hdiffHbound hconnReplace
    hpresHdisc mulPosDvdTrans_4

theorem selUniv_3 (numInProof_5 : MvPolynomialFrameCondition) (argumentInProof_8 : SymplecticGroupToEmbeddingCondition_2) :
    MvPolynomialFrameCondition_2 :=
  arithmeticAbelianHeights_190 (hdiffHboundHconnReplace numInProof_5 argumentInProof_8) posDefPosDef
    selUniv_2 dvdTransDvdMulRight_2

theorem arithmeticAbelianHeights_131 (h : MatrixSiegelCondition_7) : MatrixSiegelCondition_27 :=
  arithmeticAbelianHeights_221 h hEvenTwoPos

theorem arithmeticAbelianHeights_239 (h : MatrixSiegelCondition_97) : MatrixSiegelCondition_15 :=
  arithmeticAbelianHeights_158 h twoPosLeOfDvd

end Arithmetic.AbelianHeights
