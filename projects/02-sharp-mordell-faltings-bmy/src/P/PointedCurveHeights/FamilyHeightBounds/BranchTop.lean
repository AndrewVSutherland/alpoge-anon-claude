import P.PointedCurveHeights.ExpansionRingsOfCurves.Embedding

namespace Arithmetic.SmoothCurve

structure DomIntegralIdentityFinFaceData : Prop extends IndependentGeneratorDimensionData, TopFilterValuesRatFuncDimensionData where
  branchInProof_19 : OrderTranscendentalCondition
  evalEqZero_6 : CardFilterCardCondition

theorem QuotMonotoneConditionGradientData.compactnessRegSpecialise (s : QuotMonotoneConditionGradientData) (b : IndependentGeneratorDimensionData) : DomIntegralIdentityFinFaceData := ⟨b, s.top b, s.dimensionInProof_90 b, s.arithmeticCondition_35 b⟩

def CardConditionSchemeSettingCondition_3 : Prop := DomIntegralIdentityFinFaceData → AnalyticOnNhdSubfieldCondition
def ArithmeticSmoothCurveCondition_71 : Prop := DomIntegralIdentityFinFaceData → AnalyticOnNhdSubfieldCondition → PolynomialMvPolynomialCondition
def ArithmeticSmoothCurveCondition_73 : Prop := DomIntegralIdentityFinFaceData → PolynomialMvPolynomialCondition → TranscendentalEmbeddingCondition
def ArithmeticSmoothCurveCondition_64 : Prop := DomIntegralIdentityFinFaceData → NumberFieldSmoothCurveCondition_9
def NumberFieldBasisCondition : Prop := DomIntegralIdentityFinFaceData → ContainsSpecialLinearTopCondition
def ArithmeticSmoothCurveCondition : Prop := DomIntegralIdentityFinFaceData → MvPolynomialReflMoveIntegerCases
def ArithmeticSmoothCurveCondition_19 : Prop := DomIntegralIdentityFinFaceData → TranscendentalEmbeddingCondition → MvPolynomialReflMoveIntegerCases → SubalgebraDerivativeCondition
def ArithmeticSmoothCurveCondition_39 : Prop := DomIntegralIdentityFinFaceData → ContainsSpecialLinearTopCondition → MvPolynomialReflMoveIntegerCases → AbsoluteValueSubalgebraCondition
def ArithmeticSmoothCurveCondition_67 : Prop := DomIntegralIdentityFinFaceData → ContainsSpecialLinearTopCondition → SubalgebraValuationSubringCondition_2
def ArithmeticSmoothCurveCondition_26 : Prop := DomIntegralIdentityFinFaceData → ContainsSpecialLinearTopCondition → MvPolynomialReflMoveIntegerCases → SubalgebraValuationSubringCondition_2 → ChartAsIdealCondition
def ArithmeticSmoothCurveCondition_53 : Prop := DomIntegralIdentityFinFaceData → ContainsSpecialLinearTopCondition → MvPolynomialReflMoveIntegerCases → SubalgebraValuationSubringCondition_2 → ChartAsIdealCondition → SubalgebraValuationSubringCondition_3
def ArithmeticSmoothCurveCondition_70 : Prop := DomIntegralIdentityFinFaceData → SmoothCurvePointCondition_2
def ArithmeticSmoothCurveCondition_48 : Prop := DomIntegralIdentityFinFaceData → TranscendentalAlgebraMapCondition
def ArithmeticSmoothCurveCondition_14 : Prop := DomIntegralIdentityFinFaceData → TranscendentalAlgebraMapCondition → OrderAlgebraMapCondition
def ArithmeticSmoothCurveCondition_27 : Prop := DomIntegralIdentityFinFaceData → IsAlgebraicSmoothCurveCondition
def ArithmeticSmoothCurveCondition_15 : Prop := DomIntegralIdentityFinFaceData → PairInjectiveCondition
def ArithmeticSmoothCurveCondition_56 : Prop := DomIntegralIdentityFinFaceData → TranscendentalEmbeddingCondition → NumberFieldSmoothCurveCondition_9 → ContainsSpecialLinearTopCondition → SmoothCurvePointCondition_2 → NumberFieldSmoothCurveCondition_26
def ArithmeticSmoothCurveCondition_83 : Prop := DomIntegralIdentityFinFaceData → OrderAlgebraMapCondition → IsAlgebraicSmoothCurveCondition → PairInjectiveCondition → PerfectFieldIsAlgebraicCondition
def ArithmeticSmoothCurveCondition_29 : Prop := DomIntegralIdentityFinFaceData → NumberFieldSmoothCurveCondition_9 → MvPolynomialReflMoveIntegerCases → SubalgebraDerivativeCondition → AbsoluteValueSubalgebraCondition → SubalgebraValuationSubringCondition_3 →
  SmoothCurvePointCondition_2 → NumberFieldSmoothCurveCondition_23
def ArithmeticSmoothCurveCondition_75 : Prop := DomIntegralIdentityFinFaceData → PairInjectiveCondition → PerfectFieldIsAlgebraicCondition → NumberFieldSmoothCurveCondition_23 → ArithmeticSmoothCurveCondition_31

structure BranchData : Prop where
  branchInProof_4 : CardConditionSchemeSettingCondition_3
  branchInProof_12 : ArithmeticSmoothCurveCondition_71
  branchInProof_11 : ArithmeticSmoothCurveCondition_73
  branchInProof_18 : ArithmeticSmoothCurveCondition_64
  branchInProof_15 : NumberFieldBasisCondition
  branchInProof_16 : ArithmeticSmoothCurveCondition
  branchInProof_24 : ArithmeticSmoothCurveCondition_19
  branchInProof_8 : ArithmeticSmoothCurveCondition_39
  branchInProof_14 : ArithmeticSmoothCurveCondition_67
  branchInProof_10 : ArithmeticSmoothCurveCondition_26
  branchInProof_6 : ArithmeticSmoothCurveCondition_53
  branchInProof_13 : ArithmeticSmoothCurveCondition_70
  branchInProof_3 : ArithmeticSmoothCurveCondition_48
  branchInProof_5 : ArithmeticSmoothCurveCondition_14
  branchInProof_9 : ArithmeticSmoothCurveCondition_27
  branchInProof_22 : ArithmeticSmoothCurveCondition_15
  branchInProof_20 : ArithmeticSmoothCurveCondition_56
  branchInProof_23 : ArithmeticSmoothCurveCondition_83
  branchInProof_21 : ArithmeticSmoothCurveCondition_29
  branchInProof_25 : ArithmeticSmoothCurveCondition_75

structure BranchData_2 : Prop where
  arithmeticSmoothCurve_2 : NumberFieldSmoothCurveCondition_26
  arithmeticSmoothCurve : PerfectFieldIsAlgebraicCondition
  arithmeticSmoothCurve_3 : NumberFieldSmoothCurveCondition_23
  branchInProof_17 : ArithmeticSmoothCurveCondition_31
  branchInProof_7 : PairInjectiveCondition

theorem BranchData.top (s : BranchData) (b : DomIntegralIdentityFinFaceData) : BranchData_2 :=
  have branch' := s.branchInProof_4 b
  have hBranchIdentity_8 := s.branchInProof_12 b branch'
  have hBranchIdentity_4 := s.branchInProof_11 b hBranchIdentity_8
  have hBranchIdentity_13 := s.branchInProof_18 b
  have hBranchIdentity_10 := s.branchInProof_15 b
  have fderivEqEval := s.branchInProof_16 b
  have hBranchIdentity_5 := s.branchInProof_24 b hBranchIdentity_4 fderivEqEval
  have hBranchIdentity_15 := s.branchInProof_8 b hBranchIdentity_10 fderivEqEval
  have hBranchIdentity_17 := s.branchInProof_14 b hBranchIdentity_10
  have hBranchIdentity_6 := s.branchInProof_10 b hBranchIdentity_10 fderivEqEval hBranchIdentity_17
  have hBranchIdentity_14 := s.branchInProof_6 b hBranchIdentity_10 fderivEqEval hBranchIdentity_17 hBranchIdentity_6
  have hBranchIdentity_7 := s.branchInProof_13 b
  have hBranchIdentity_9 := s.branchInProof_3 b
  have hBranchIdentity_12 := s.branchInProof_5 b hBranchIdentity_9
  have hBranchIdentity_16 := s.branchInProof_9 b
  have hBranchIdentity_18 := s.branchInProof_22 b
  have hBranchIdentity_11 := s.branchInProof_20 b hBranchIdentity_4 hBranchIdentity_13 hBranchIdentity_10 hBranchIdentity_7
  have hBranchIdentity_20 := s.branchInProof_23 b hBranchIdentity_12 hBranchIdentity_16 hBranchIdentity_18
  have hBranchIdentity_19 := s.branchInProof_21 b hBranchIdentity_13 fderivEqEval hBranchIdentity_5 hBranchIdentity_15 hBranchIdentity_14
    hBranchIdentity_7
  have hBranchIdentity_3 := s.branchInProof_25 b hBranchIdentity_18 hBranchIdentity_20 hBranchIdentity_19
  ⟨hBranchIdentity_11, hBranchIdentity_20, hBranchIdentity_19, hBranchIdentity_3, hBranchIdentity_18⟩

end Arithmetic.SmoothCurve
