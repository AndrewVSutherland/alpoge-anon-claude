import P.ArithmeticHyperbolicity.PluriformHeightBounds.Frames2

namespace Arithmetic.BombieriLang

def ArithmeticCondition_78 : Prop := CharZeroFiniteDimensionalCondition_8 → CharZeroFiniteDimensionalCondition_5 → CharZeroIsAlgClosedCondition_27

def ArithmeticCondition_528 : Prop := CharZeroIsAlgClosedCondition_27 → ValuationSubringPolynomialCondition_2

def ArithmeticCondition_23 : Prop := ValuationSubringPolynomialCondition_2 → CharZeroValuationSubringCondition_21 → CharZeroIsAlgClosedCondition_16

def ArithmeticCondition_119 : Prop := CharZeroIsAlgClosedCondition_16 → IsLocalRingValuationSubringCondition

def ArithmeticCondition_30 : Prop := IsLocalRingValuationSubringCondition → PrimeCharPCondition_17 → MvPolynomialNatDegreeCondition_2

def ArithmeticCondition_567 : Prop := IsLocalRingValuationSubringCondition → PrimeCharPCondition_17 → NumberFieldModelCondition_7

def ArithmeticCondition_374 : Prop := ValuationSubringValuationCondition_2 → PointAbsoluteValueCondition → CharZeroValuationSubringCondition_23 → NumberFieldModelCondition_7 → NumberFieldModelCondition_9

def FramesCondition_8 : Prop := FramesImpl → MvPolynomialNatDegreeCondition_2 → NumberFieldModelCondition_9 → NumberFieldModelCondition_8

def ArithmeticCondition_400 : Prop := NumberFieldModelCondition_8 → ModelMvPolynomialCondition_2 → NumberFieldModelCondition_4

def ArithmeticCondition_389 : Prop := NumberFieldModelCondition_4 → NumberFieldModelCondition_6

def ArithmeticCondition_581 : Prop := NumberFieldModelCondition_6 → NumberFieldFunctionFieldCondition

structure BirationalData : Prop where
  localFrameInProof_3 : CharZeroFiniteDimensionalCondition_8
  localFrameInProof_2 : CharZeroFiniteDimensionalCondition_5
  compactnessInProof : ArithmeticCondition_78
  liftInProof_12 : ArithmeticCondition_528
  localFrameInProof_5 : CharZeroValuationSubringCondition_21
  retraction : ArithmeticCondition_23
  localFrame : ArithmeticCondition_119
  evaluation : PrimeCharPCondition_17
  compactness : ValuationSubringValuationCondition_2
  localFrameInProof : PointAbsoluteValueCondition
  localFrameInProof_4 : CharZeroValuationSubringCondition_23
  valuesDsimp_2 : ArithmeticCondition_30
  arithmeticCondition_53 : ArithmeticCondition_567
  arithmeticCondition_39 : ArithmeticCondition_374
  framesCondition_2 : FramesCondition_8
  localFrameInProof_6 : ModelMvPolynomialCondition_2
  integralFilter_2 : ArithmeticCondition_400
  integralFilter_5 : ArithmeticCondition_389
  integralFilter_4 : ArithmeticCondition_581

theorem integralInProof_4 (s : BirationalData) (frames : FramesImpl) : NumberFieldModelCondition_4 ∧ NumberFieldModelCondition_6 ∧ NumberFieldFunctionFieldCondition := by
  have localFrameInProof_3 : CharZeroFiniteDimensionalCondition_8 := s.localFrameInProof_3
  have localFrameInProof_2 : CharZeroFiniteDimensionalCondition_5 := s.localFrameInProof_2
  have compactnessInProof : CharZeroIsAlgClosedCondition_27 := s.compactnessInProof localFrameInProof_3 localFrameInProof_2
  have liftInProof_12 : ValuationSubringPolynomialCondition_2 := s.liftInProof_12 compactnessInProof
  have localFrameInProof_5 : CharZeroValuationSubringCondition_21 := s.localFrameInProof_5
  have retraction : CharZeroIsAlgClosedCondition_16 := s.retraction liftInProof_12 localFrameInProof_5
  have localFrame : IsLocalRingValuationSubringCondition := s.localFrame retraction
  have evaluation : PrimeCharPCondition_17 := s.evaluation
  have compactness : ValuationSubringValuationCondition_2 := s.compactness
  have localFrameInProof : PointAbsoluteValueCondition := s.localFrameInProof
  have localFrameInProof_4 : CharZeroValuationSubringCondition_23 := s.localFrameInProof_4
  have valuesDsimp_2 : MvPolynomialNatDegreeCondition_2 := s.valuesDsimp_2 localFrame evaluation
  have arithmeticCondition_53 : NumberFieldModelCondition_7 := s.arithmeticCondition_53 localFrame evaluation
  have arithmeticCondition_39 : NumberFieldModelCondition_9 := s.arithmeticCondition_39 compactness localFrameInProof localFrameInProof_4 arithmeticCondition_53
  have framesCondition_2 : NumberFieldModelCondition_8 := s.framesCondition_2 frames valuesDsimp_2 arithmeticCondition_39
  have localFrameInProof_6 : ModelMvPolynomialCondition_2 := s.localFrameInProof_6
  have integralFilter_2 : NumberFieldModelCondition_4 := s.integralFilter_2 framesCondition_2 localFrameInProof_6
  have integralFilter_5 : NumberFieldModelCondition_6 := s.integralFilter_5 integralFilter_2
  have integralFilter_4 : NumberFieldFunctionFieldCondition := s.integralFilter_4 integralFilter_5
  exact ⟨integralFilter_2, integralFilter_5, integralFilter_4⟩

end Arithmetic.BombieriLang
