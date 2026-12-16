import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ArithmeticAbelianHeights
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.AckLtAckRight
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.SuccPowSucc
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MinFactorialLtOfLtOfLe
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.UnfoldExp
import P.FaltingsHeightBounds.ThetaMapInjectivity.HcongIsUnitIffNeZero2
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HcongDvdTrans
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HcongMatrix2
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HcongEqZeroOrPos2
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ExpSucc
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LtOfLtOfLeMinLeRight
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.EqZeroOrPosExp
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MatrixSiegel2
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.DvdTransCast
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HframeAck
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.UnfoldLeMin
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.UnfoldFactorial
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.UnfoldAck
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HceilCeilLe
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.UnfoldLtOfLtOfLe


namespace Arithmetic.AbelianHeights

theorem arithmeticAbelianHeights_48 : MinFactorialCondition :=
  arithmeticAbelianHeights_161 unfoldLtOfLtOfLe

theorem hcongMatrix_4 : ArithmeticAbelianHeightsCondition_155 :=
  arithmeticAbelianHeights_212 hcongEqZeroOrPos_2
    hcongMatrix_3

theorem valuePos_70 :
    ∀ g : ℕ, 0 < 4 ∧ ThetaEmbeddingBounds.MatrixSymplecticGroupCondition_4 g 2 4 :=
  valuePos_142 hcongEqZeroOrPos_2
    hcongMatrix_3

theorem hcongHunitMatrixSiegel (hInj : MatrixSiegelCondition_18)
    (hnz : MatrixSiegelCondition_3) : ArithmeticAbelianHeightsCondition_142 :=
  hcongHunit hcongIsUnitIffNeZero_2 matrixSiegel_6
    dvdTransCast hcongDvdTrans hInj hnz

theorem valuePos_61 (hInj : MatrixSiegelCondition_18)
    (hnz : MatrixSiegelCondition_3) :
    ∀ g : ℕ, 0 < 12 ∧ ThetaEmbeddingBounds.MatrixSymplecticGroupCondition_3 g 12 :=
  valuePos_125 hcongIsUnitIffNeZero_2 matrixSiegel_6
    dvdTransCast hcongDvdTrans hInj hnz

theorem expSuccUnfoldExp : MinFactorialAckCondition :=
  arithmeticAbelianHeights_231 ackLtAckRight succPowSucc_19 expSucc
    unfoldLeMin unfoldExp_2 eqZeroOrPosExp
    hceilCeilLe minFactorialLtOfLtOfLe ltOfLtOfLeMinLeRight
    unfoldFactorial unfoldAck hframeAck

end Arithmetic.AbelianHeights

