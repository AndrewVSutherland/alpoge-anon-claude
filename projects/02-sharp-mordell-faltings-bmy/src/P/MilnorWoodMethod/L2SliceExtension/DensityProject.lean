import P.MilnorWoodMethod.L2SliceExtension.SchemeSetting

namespace Arithmetic.MilnorWood.L2Extension
open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

structure SchemeBranchSmoothCurveIntegralData : Prop where
  fderivInProof : SpaceContDiffAtCondition
  differentiableAtGtTop : SpaceIsOpenCondition
  first : CoordsSpaceFderivMemLpData
  second : SpaceContDiffAtFderivMemLpData

structure GermMassFormDensityData : Prop extends SchemeBranchSmoothCurveIntegralData where
  germ : ForAllDataCondition
  mass : ForAllDataCondition_7
  form : SpaceContinuousOnCondition

def ArithmeticCondition_495 : Prop := CoordsSpaceFderivMemLpData → SpaceContDiffAtFderivMemLpData

def ArithmeticCondition_394 : Prop := SchemeBranchSmoothCurveIntegralData → SpaceContDiffCondition → SpaceContDiffCondition_5

def ArithmeticCondition_443 : Prop := SchemeBranchSmoothCurveIntegralData → SpaceContDiffCondition_5 → SpaceIsOpenCondition_10

def ArithmeticCondition_458 : Prop := SchemeBranchSmoothCurveIntegralData → SpaceIsCompactCondition

def ArithmeticCondition_342 : Prop := SchemeBranchSmoothCurveIntegralData → SpaceIsCompactCondition → SpaceIsCompactCondition_3

def ArithmeticCondition_538 : Prop := SchemeBranchSmoothCurveIntegralData → PivotHeightOneSpectrumInfiniteData

def ArithmeticCondition_505 : Prop := SchemeBranchSmoothCurveIntegralData → SpaceAnalyticAtCondition_2

def CutOutInWeightFinrankCondition : Prop := SchemeBranchSmoothCurveIntegralData → CutOutInWeightImpl

def ArithmeticCondition_592 : Prop := SchemeBranchSmoothCurveIntegralData → MvPolynomialSpaceCondition_2

def LiftCondition_11 : Prop := SchemeBranchSmoothCurveIntegralData → ConeNumberFieldCondition_3

def ArithmeticCondition_126 : Prop := SchemeBranchSmoothCurveIntegralData → ForAllDataCondition

def ArithmeticCondition_533 : Prop := ForAllDataCondition → ForAllDataCondition_7

def ArithmeticHyperbolicCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → ForAllDataCondition → SpaceContinuousOnCondition

def ArithmeticCondition_452 : Prop := GermMassFormDensityData → FrameGenusCondition_2 → SpaceIsOpenCondition_10 → MeasurableSpaceTopologicalSpace_5

def ArithmeticCondition_144 : Prop := GermMassFormDensityData → MeasurableSpaceMeasureCondition_4 → CharZeroModelCondition_11

def ArithmeticCondition_571 : Prop := GermMassFormDensityData → SpaceIsCompactCondition_3 → CharZeroModelCondition_11 → MeasurableSpaceTopologicalSpace_5 → ConeNumberFieldCondition_3 → MeasurableSpaceTopologicalSpace_3

def ArithmeticCondition_467 : Prop := GermMassFormDensityData → AddSubgroupFinsuppCondition → MeasurableSpaceTopologicalSpace_2

def LiftRegularCondition : Prop := GermMassFormDensityData → SpaceIsOpenCondition_2 → RegularImpl

def RegularCondition_7 : Prop := GermMassFormDensityData → PivotHeightOneSpectrumInfiniteData → MeasurableSpaceTopologicalSpace_3 → MeasurableSpaceTopologicalSpace_2 → RegularImpl → HomogeneousElimCondition

def ArithmeticHyperbolicCondition_4 : Prop := GermMassFormDensityData → IntegralIdentityLogCondition_2 → SpaceRootCondition

def CutOutInWeightInitConditionCondition : Prop := GermMassFormDensityData → IntegralIdentityLogCondition_2 → CutOutInWeightImpl → SpaceAnalyticAtCondition_2 → InitCondition

def InitConditionCondition : Prop := GermMassFormDensityData → IntegralIdentityLogCondition_2 → SpaceAnalyticAtCondition_2 → InitCondition → HomogeneousElimCondition → MeasurableSpaceTopologicalSpace_6

def ArithmeticCondition_587 : Prop := GermMassFormDensityData → IntegralIdentityLogCondition_2 → SpaceAnalyticAtCondition_2 → SpaceRootCondition → MeasurableSpaceTopologicalSpace_6 → MeasurableSpaceTopologicalSpace_7

def ArithmeticCondition_411 : Prop := GermMassFormDensityData → NormedAddCommGroupInnerProduct → MeasurableSpaceTopologicalSpace

def ArithmeticCondition_42 : Prop := GermMassFormDensityData → MeasurableSpaceTopologicalSpace → ContinuousDifferentiableAtCondition

def ArithmeticCondition_392 : Prop := GermMassFormDensityData → MvPolynomialSpaceCondition_2 → MeasurableSpaceTopologicalSpace_7 → ContinuousDifferentiableAtCondition → MeasurableSpaceTopologicalSpace_4

def SchemeSettingCondition : Prop := ForAllDataCondition → FderivMvPolynomialCondition → TopologicalSpaceT2SpaceCondition → SchemeSettingImpl

def ArithmeticCondition_540 : Prop := IntegralIdentityLogCondition_2 → TopologicalSpaceMeasurableSpace

def SchemeSmoothCurveCondition : Prop := GermMassFormDensityData → IntegralIdentityLogCondition_2 → SpaceAnalyticAtCondition_2 → ENNRealOfRealCondition_2 → SchemeSettingImpl → TopologicalSpaceMeasurableSpace → MeasurableSpaceTopologicalSpace_4 →
    EtaleCoordinatesCoordConstPrimesData

def ArithmeticCondition_352 : Prop := IntegralIdentityLogCondition_2 → ValuationSubringMvPolynomial_3 → EtaleCoordinatesCoordConstPrimesData → TopologicalSpaceCharpolyIdentity

structure BirationalData : Prop where
  powerSeriesDualNumber : CoordsSpaceFderivMemLpData
  idealWittVector : ArithmeticCondition_495
  arithmeticCondition_126 : ArithmeticCondition_394
  arithmeticCondition_111 : ArithmeticCondition_443
  partition : FrameGenusCondition_2
  maxMin_6 : ArithmeticCondition_458
  arithmeticCondition_82 : ArithmeticCondition_342
  arithmeticCondition_147 : ArithmeticCondition_538
  arithmeticCondition_32 : ArithmeticCondition_505
  cut : CutOutInWeightFinrankCondition
  integralLeB : ArithmeticCondition_592
  subInProof_19 : IntegralIdentityLogCondition_2
  density : ENNRealOfRealCondition_2
  project : MeasurableSpaceMeasureCondition_4
  hMap_65 : AddSubgroupFinsuppCondition
  diagonal : NormedAddCommGroupInnerProduct
  hcoeffHnorm : LiftCondition_11
  arithmeticCondition_7 : ArithmeticCondition_126
  arithmeticCondition_84 : ArithmeticCondition_533
  birationalInProof_3 : ArithmeticHyperbolicCondition_2
  arithmeticCondition_86 : ArithmeticCondition_452
  decompose : ArithmeticCondition_144
  arithmeticCondition_148 : ArithmeticCondition_571
  arithmeticCondition_109 : ArithmeticCondition_467
  regular : LiftRegularCondition
  subringMatrix_7 : RegularCondition_7
  existsElimMulComm : ArithmeticHyperbolicCondition_4
  famZMod_3 : CutOutInWeightInitConditionCondition
  densityInProof : InitConditionCondition
  arithmeticCondition_44 : ArithmeticCondition_587
  commuteInProof_10 : ArithmeticCondition_411
  limit : ArithmeticCondition_42
  arithmeticCondition_63 : ArithmeticCondition_392
  placeDistinct : SchemeSettingCondition
  arithmeticCondition_59 : ArithmeticCondition_540
  extension : SchemeSmoothCurveCondition
  filterTopBGt : ArithmeticCondition_352

theorem BirationalData.top (s : BirationalData) (birationalInProof_4 : SpaceContDiffAtCondition) (birationalInProof : SpaceIsOpenCondition)
    (birationalInProof_19 : SpaceContDiffCondition) (birationalInProof_16 : SpaceIsOpenCondition_2) (hMap_31 : FderivMvPolynomialCondition) (remInProof : TopologicalSpaceT2SpaceCondition)
    (globalInProof_6 : ValuationSubringMvPolynomial_3) : EtaleCoordinatesCoordConstPrimesData ∧ TopologicalSpaceCharpolyIdentity := by
  have powerSeriesDualNumber : CoordsSpaceFderivMemLpData := s.powerSeriesDualNumber
  have idealWittVector : SpaceContDiffAtFderivMemLpData := s.idealWittVector powerSeriesDualNumber
  have evalEqPow : SchemeBranchSmoothCurveIntegralData := ⟨birationalInProof_4, birationalInProof, powerSeriesDualNumber, idealWittVector⟩
  have arithmeticCondition_126 : SpaceContDiffCondition_5 := s.arithmeticCondition_126 evalEqPow birationalInProof_19
  have arithmeticCondition_111 : SpaceIsOpenCondition_10 := s.arithmeticCondition_111 evalEqPow arithmeticCondition_126
  have partition : FrameGenusCondition_2 := s.partition
  have maxMin_6 : SpaceIsCompactCondition := s.maxMin_6 evalEqPow
  have arithmeticCondition_82 : SpaceIsCompactCondition_3 := s.arithmeticCondition_82 evalEqPow maxMin_6
  have arithmeticCondition_147 : PivotHeightOneSpectrumInfiniteData := s.arithmeticCondition_147 evalEqPow
  have arithmeticCondition_32 : SpaceAnalyticAtCondition_2 := s.arithmeticCondition_32 evalEqPow
  have cut : CutOutInWeightImpl := s.cut evalEqPow
  have integralLeB : MvPolynomialSpaceCondition_2 := s.integralLeB evalEqPow
  have subInProof_19 : IntegralIdentityLogCondition_2 := s.subInProof_19
  have density : ENNRealOfRealCondition_2 := s.density
  have project : MeasurableSpaceMeasureCondition_4 := s.project
  have hMap_65 : AddSubgroupFinsuppCondition := s.hMap_65
  have diagonal : NormedAddCommGroupInnerProduct := s.diagonal
  have hcoeffHnorm : ConeNumberFieldCondition_3 := s.hcoeffHnorm evalEqPow
  have arithmeticCondition_7 : ForAllDataCondition := s.arithmeticCondition_7 evalEqPow
  have arithmeticCondition_84 : ForAllDataCondition_7 := s.arithmeticCondition_84 arithmeticCondition_7
  have birationalInProof_3 : SpaceContinuousOnCondition := s.birationalInProof_3 evalEqPow arithmeticCondition_7
  have limitInProof : GermMassFormDensityData := ⟨evalEqPow, arithmeticCondition_7, arithmeticCondition_84, birationalInProof_3⟩
  have arithmeticCondition_86 : MeasurableSpaceTopologicalSpace_5 := s.arithmeticCondition_86 limitInProof partition arithmeticCondition_111
  have decompose : CharZeroModelCondition_11 := s.decompose limitInProof project
  have arithmeticCondition_148 : MeasurableSpaceTopologicalSpace_3 := s.arithmeticCondition_148
    limitInProof arithmeticCondition_82 decompose arithmeticCondition_86 hcoeffHnorm
  have arithmeticCondition_109 : MeasurableSpaceTopologicalSpace_2 := s.arithmeticCondition_109 limitInProof hMap_65
  have regular : RegularImpl := s.regular limitInProof birationalInProof_16
  have subringMatrix_7 : HomogeneousElimCondition := s.subringMatrix_7
    limitInProof arithmeticCondition_147 arithmeticCondition_148 arithmeticCondition_109 regular
  have existsElimMulComm : SpaceRootCondition := s.existsElimMulComm limitInProof subInProof_19
  have famZMod_3 : InitCondition := s.famZMod_3 limitInProof subInProof_19 cut arithmeticCondition_32
  have densityInProof : MeasurableSpaceTopologicalSpace_6 := s.densityInProof
    limitInProof subInProof_19 arithmeticCondition_32 famZMod_3 subringMatrix_7
  have arithmeticCondition_44 : MeasurableSpaceTopologicalSpace_7 := s.arithmeticCondition_44
    limitInProof subInProof_19 arithmeticCondition_32 existsElimMulComm densityInProof
  have commuteInProof_10 : MeasurableSpaceTopologicalSpace := s.commuteInProof_10 limitInProof diagonal
  have limit : ContinuousDifferentiableAtCondition := s.limit limitInProof commuteInProof_10
  have arithmeticCondition_63 : MeasurableSpaceTopologicalSpace_4 := s.arithmeticCondition_63 limitInProof integralLeB arithmeticCondition_44 limit
  have placeDistinct : SchemeSettingImpl := s.placeDistinct arithmeticCondition_7 hMap_31 remInProof
  have arithmeticCondition_59 : TopologicalSpaceMeasurableSpace := s.arithmeticCondition_59 subInProof_19
  have extension : EtaleCoordinatesCoordConstPrimesData := s.extension
    limitInProof subInProof_19 arithmeticCondition_32 density placeDistinct arithmeticCondition_59 arithmeticCondition_63
  have filterTopBGt : TopologicalSpaceCharpolyIdentity := s.filterTopBGt subInProof_19 globalInProof_6 extension
  exact ⟨extension, filterTopBGt⟩

end Arithmetic.MilnorWood.L2Extension
