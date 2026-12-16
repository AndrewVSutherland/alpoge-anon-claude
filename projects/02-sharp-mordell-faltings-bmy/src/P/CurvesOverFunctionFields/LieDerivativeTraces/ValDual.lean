import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix

namespace Arithmetic.FunctionFieldCurves.Height

open LieDerivativeTraces

theorem valDual (t1 : EndConditionCondition_5) (t2 : EndConditionCondition_4) (t3Impl : EndConditionCondition_3) (univPiFinset : RedConditionCondition) (h1 : ArithmeticConditionCondition_50) (h2 : ArithmeticConditionMatrixCondition)
    (h3 : ArithmeticConditionMatrixCondition_2) (h4 : ArithmeticCondition_123) (h5 : MatrixConditionCondition_17) (h6Impl : MatrixConditionCondition_16) (h7 : MatrixCondition_44) (h8Impl : AbcRelativeFixedDegreeCondition_2)
    (h9Impl : MatrixSchemeConditionCondition) (h10Impl : MatrixBaseCondition) (h11Impl : SchemeConditionMatrixCondition) (h12 : SchemeCondition) (h13 : ArithmeticCondition_41) (depCondition_6 : MatrixPositivityCondition_2)
    (depInProof_131 : MatrixPositivityCondition) (expInProof_148 : LiftPositivityCondition) (c : CardInjectiveSupportMonomialPrimes) (a : NormValuationMeanVData) (m : SkelGaussSumVertexParData) (f : SubgroupCoreConditionCondition)
    (b : GenusConditionSubmoduleCondition) (s : GenusConditionEtaleCoordinates) (u : GenusConditionDeltaCondition) : PositivityImpl :=
  have co := t1 c
  have ex := h6Impl c a s b co (h1 c m f co (t2 c) (t3Impl c co (t2 c))) (h3 c m f co (univPiFinset c a m f) (h2 c m)) (h4 a)
  have fl := h10Impl c a b (h5 a) ex (h8Impl c a b co (h4 a))
  have memSupportIffCoeffSum := h11Impl c a b (h5 a)
  have up := h12 u fl memSupportIffCoeffSum
  have sg := depCondition_6 (h9Impl c b u (h5 a) (h7 c a b co (h4 a))) up (h13 c a b u)
  expInProof_148 a u up sg (depInProof_131 a b (h5 a) fl memSupportIffCoeffSum (h13 c a b u) sg)

end Arithmetic.FunctionFieldCurves.Height
