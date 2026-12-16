import P.PointedCurveHeights.FunctionFieldModels.ProveClosedDistanceConstraintsMap
import P.PointedCurveHeights.FunctionFieldModels.RegularCondition
import P.PointedCurveHeights.FunctionFieldModels.RegularCondition3
import P.PointedCurveHeights.FunctionFieldModels.OffOrder
import P.PointedCurveHeights.FunctionFieldModels.GenHaveIMap
import P.PointedCurveHeights.FunctionFieldModels.KeyAbsoluteValue
import P.PointedCurveHeights.FunctionFieldModels.ResidueFieldHC
import P.PointedCurveHeights.FunctionFieldModels.ModelCondition
import P.PointedCurveHeights.FunctionFieldModels.RegularCondition2
import P.PointedCurveHeights.FunctionFieldModels.FiniteDimensionalEqOrder
import P.PointedCurveHeights.FunctionFieldModels.RegularCondition4
import P.PointedCurveHeights.FunctionFieldModels.NormIdentityNormNonneg
import P.PointedCurveHeights.FunctionFieldModels.BGtImage
import P.PointedCurveHeights.FunctionFieldModels.NumberFieldFinrankConditionConst
import P.PointedCurveHeights.FunctionFieldModels.HahnSeriesCoeffSmulEq
import P.PointedCurveHeights.FunctionFieldModels.AdjoinMinpoly
import P.PointedCurveHeights.FunctionFieldModels.OrderOrderIdentity

namespace Arithmetic.MilnorWood.Field

theorem filterInProof_2 : BirationalData where
  closure := proveClosedDistanceConstraintsMap
  regular := secInProof_2
  dimensionInProof_118 := keyAbsoluteValue
  haveIPrime := normIdentityNormNonneg
  dimensionInProof_3 := orderOrderIdentity
  cardLeDistBound := offInProof_2
  subgroupInProof_28 := genHaveIMap
  dimension := regularCondition
  gEqInl := regularCondition_2
  parameter := regularCondition_7
  expansion := regularCondition_5
  model := residueFieldHC
  existsSubalgebraDistCondition := modelCondition_6
  arithmeticCondition_89 := bGtImage

end Arithmetic.MilnorWood.Field
