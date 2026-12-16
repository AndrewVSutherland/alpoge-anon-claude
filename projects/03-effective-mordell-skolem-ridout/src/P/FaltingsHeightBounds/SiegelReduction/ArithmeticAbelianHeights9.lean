module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights2
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition6

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem arithmeticAbelianHeights_185 (hA : MatrixSymplecticGroupCondition) (hM : MatrixPosDefCondition_6)
    (hD : MatrixSiegelCondition_65) (hR : ArithmeticAbelianHeightsCondition_65) (hMem : MatrixSiegelCondition_42)
    (spanInProof_20 : MatrixSiegelCondition_43) (hN : MatrixSiegelCondition_11) (hT : ArithmeticAbelianHeightsCondition_73)
    (hS : MatrixSiegelCondition_5) (hRed : MatrixSiegelCondition_89)
    (hTr : ArithmeticAbelianHeightsCondition_59) (hF : ArithmeticAbelianHeightsCondition_88)
    (argumentInProof_17 : MatrixSiegelCondition_55) (hJSubsetIci : MatrixSiegelCondition_50) (argumentInProof_8 : SymplecticGroupToEmbeddingCondition_2)
    (hJC : ArithmeticAbelianHeightsCondition_183) (hJP : ArithmeticAbelianHeightsCondition_111) (numInProof_5 : MvPolynomialFrameCondition)
    (argumentInProof_109 : ArithmeticAbelianHeightsCondition_109) (hG : IdealMvPolynomialCondition_20)
    (reflInProof_16 : IdealMvPolynomialCondition_24) (hH : MvPolynomialIsConnectedCondition_4)
    (hL : MvPolynomialContinuousOnCondition) (hMc : ArithmeticAbelianHeightsCondition_56) (hI : IdealMvPolynomialCondition_15)
    (argumentInProof_27 : ArithmeticAbelianHeightsCondition_95) : ZeroLocusEvalCondition_4 :=
  argumentInProof_27 (hJP hS hJSubsetIci) (argumentInProof_109 numInProof_5)
    (arithmeticAbelianHeights_114 hA hM hD hR hMem spanInProof_20 hN hT hS hRed hTr hF) hS hJSubsetIci
    (hJC hA (arithmeticAbelianHeights_122 hA hM hD hR) argumentInProof_8 hS hJSubsetIci argumentInProof_17) hG reflInProof_16 (hMc hH hL) hI

theorem arithmeticAbelianHeights_190 (hJImpl : ZeroLocusEvalCondition_4) (hH : MatrixSiegelCondition_28)
    (hC : ArithmeticAbelianHeightsCondition_53) (hO : ArithmeticAbelianHeightsCondition_134) : MvPolynomialFrameCondition_2 :=
  hO hJImpl (arithmeticAbelianHeights_148 hH hC)

end Arithmetic.AbelianHeights
