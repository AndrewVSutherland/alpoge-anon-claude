import P.FaltingsHeightBounds.ThetaMapInjectivity.MaxHbase
import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights4
import P.FaltingsHeightBounds.ThetaMapInjectivity.MatrixSiegelCondition
import P.FaltingsHeightBounds.ThetaMapInjectivity.LtOfLeOfLtMulLeMulLeft
import P.FaltingsHeightBounds.ThetaMapInjectivity.HpropInlIdentity
import P.FaltingsHeightBounds.ThetaMapInjectivity.TwoTwoNeZero
import P.FaltingsHeightBounds.ThetaMapInjectivity.IsRightElim

namespace Arithmetic.AbelianHeights

theorem valuePos_103 (argumentInProof_3 : MatrixSiegelCondition_49)
    (hCD : MvPolynomialIsWeightedHomogeneous_2) : ArithmeticAbelianHeightsCondition_21 :=
  maxHbase_2 argumentInProof_3 arithmeticAbelianHeights_105 hCD
    HomBindEvenIffTwoDvdTheory.hpropInlIdentity HomBindEvenIffTwoDvdTheory.twoTwoNeZero
    HomBindEvenIffTwoDvdTheory.zIdentityNeIff HomBindEvenIffTwoDvdTheory.differentiableDifferentiableOnUniv
    HomBindEvenIffTwoDvdTheory.factorialMulPos valuePos_72
    isRightElim_2

theorem valuePos_173 (argumentInProof_3 : MatrixSiegelCondition_49)
    (hBD : MvPolynomialIsWeightedHomogeneous) : ArithmeticAbelianHeightsCondition_21 :=
  hpropHcongHEHprop argumentInProof_3 hBD HomBindEvenIffTwoDvdTheory.hpropInlIdentity
    HomBindEvenIffTwoDvdTheory.twoTwoNeZero HomBindEvenIffTwoDvdTheory.zIdentityNeIff
    HomBindEvenIffTwoDvdTheory.differentiableDifferentiableOnUniv HomBindEvenIffTwoDvdTheory.factorialMulPos
    valuePos_72 isRightElim_2

end Arithmetic.AbelianHeights
