import P.ArithmeticHyperbolicity.PluriformHeightBounds.Frames
import P.ArithmeticHyperbolicity.PluriformHeightBounds.EqOrNeCoeffIdentity
import P.ArithmeticHyperbolicity.BirationalValuations.Arithmetic
import P.ArithmeticHyperbolicity.PluriformHeightBounds.CharZeroCharZeroOfInjectiveAlgebra
import P.ArithmeticHyperbolicity.BirationalValuations.AlgCharZero
import P.ArithmeticHyperbolicity.BirationalValuations.PosBound
import P.ArithmeticHyperbolicity.PluriformHeightBounds.IsAlgebraicAlgebraMapIntermediate
import P.ArithmeticHyperbolicity.PluriformHeightBounds.AlgebraicClosure
import P.ArithmeticHyperbolicity.BirationalValuations.Derivation
import P.ArithmeticHyperbolicity.PluriformHeightBounds.Indicator
import P.ArithmeticHyperbolicity.PluriformHeightBounds.IdealSubring
import P.ArithmeticHyperbolicity.BirationalValuations.OnePosCastZero
import P.ArithmeticHyperbolicity.BirationalValuations.ReplaceSucc
import P.ArithmeticHyperbolicity.BirationalValuations.HbaseCharZero
import P.ArithmeticHyperbolicity.BirationalValuations.MonicCondition
import P.ArithmeticHyperbolicity.PluriformHeightBounds.FramesCharZero
import P.ArithmeticHyperbolicity.BirationalValuations.Point
import P.ArithmeticHyperbolicity.PluriformHeightBounds.IsHomogeneousOneAeval
import P.ArithmeticHyperbolicity.PluriformHeightBounds.MvPolynomial
import P.ArithmeticHyperbolicity.PluriformHeightBounds.CountSize
import P.ArithmeticHyperbolicity.BirationalValuations.IntermediateFieldAdjoin
import P.ArithmeticHyperbolicity.BirationalValuations.Const
import P.ArithmeticHyperbolicity.SpecializationHeights.HleadAlgebraMap
import P.ArithmeticHyperbolicity.PluriformHeightBounds.FramesCondition
import P.ArithmeticHyperbolicity.SpecializationHeights.Preimage
import P.ArithmeticHyperbolicity.SpecializationHeights.OfFiniteNum
import P.ArithmeticHyperbolicity.SpecializationHeights.NatDegree
import P.ArithmeticHyperbolicity.BirationalValuations.AlgRel
import P.ArithmeticHyperbolicity.PluriformHeightBounds.HdenseHspec
import P.ArithmeticHyperbolicity.SpecializationHeights.HsurjCoord

namespace Arithmetic.BombieriLang

theorem filterInProof_2 : BirationalData where
  localFrameInProof_3 := eqOrNeCoeffIdentity
  localFrameInProof_2 := arithmeticInProof_186
  compactnessInProof := charZeroCharZeroOfInjectiveAlgebra_35
  liftInProof_12 := algCharZero
  localFrameInProof_5 := charZeroCharZeroOfInjectiveAlgebra_36
  retraction := isAlgebraicAlgebraMapIntermediate
  localFrame := algebraicClosureInProof_12
  evaluation := derivationInProof_22
  compactness := continuousContinuousApply
  localFrameInProof := idealImageSubsetNonunitsValuation
  localFrameInProof_4 := onePosCastZero
  valuesDsimp_2 := replaceSucc
  arithmeticCondition_53 := hbaseCharZero
  arithmeticCondition_39 := compactnessHbase
  framesCondition_2 := framesCharZero
  localFrameInProof_6 := mvPolynomialAeval_34
  integralFilter_2 := isHomogeneousOneAeval
  integralFilter_5 := succPiTensorProduct
  integralFilter_4 := hdenseHspec_2

theorem integralFilter_2 : NumberFieldModelCondition_4 := (integralInProof_4 filterInProof_2 framesInProof_4).1

theorem integralFilter_5 : NumberFieldModelCondition_6 := (integralInProof_4 filterInProof_2 framesInProof_4).2.1

theorem integralFilter_4 : NumberFieldFunctionFieldCondition := (integralInProof_4 filterInProof_2 framesInProof_4).2.2

theorem algebraicClosureInProof_3 : IsLocalRingValuationSubringCondition := algebraicClosureInProof_12 (isAlgebraicAlgebraMapIntermediate
  (algCharZero (charZeroCharZeroOfInjectiveAlgebra_35 eqOrNeCoeffIdentity arithmeticInProof_186)) charZeroCharZeroOfInjectiveAlgebra_36)

theorem subgroupSymplecticGroup : CharZeroModelCondition_3 ∧ CharZeroFiniteDimensionalCondition_9 ∧ CharZeroIntermediateFieldCondition_41 :=
  imagePlace framesInProof_4 algebraicClosureInProof_3 derivationInProof_22 continuousContinuousApply idealImageSubsetNonunitsValuation mvPolynomialAeval_34
    hleadAlgebraMap towerInProof_10 ofFiniteNum intermediateFieldAdjoin_11 compactnessCharZero
    framesCondition_3 natDegreeInProof_6 algRel hdenseHspec
    hsurjCoord

theorem arithmeticInProof_100 : CharZeroModelCondition_3 := subgroupSymplecticGroup.1

theorem arithmeticInProof_210 : CharZeroFiniteDimensionalCondition_9 := subgroupSymplecticGroup.2.1

theorem arithmeticInProof_205 : CharZeroIntermediateFieldCondition_41 := subgroupSymplecticGroup.2.2

end Arithmetic.BombieriLang
