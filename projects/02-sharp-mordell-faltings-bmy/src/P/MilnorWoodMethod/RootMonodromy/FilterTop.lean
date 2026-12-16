import P.MilnorWoodMethod.HurwitzSystems.OrderFilter2
import P.MilnorWoodMethod.RootMonodromy.OneIdentityIsomorphic
import P.MilnorWoodMethod.RootMonodromy.PermMulAut
import P.MilnorWoodMethod.RootMonodromy.ProdIdentityInjective
import P.MilnorWoodMethod.RootMonodromy.LiftHlift
import P.MilnorWoodMethod.RootMonodromy.CIdentityFilter
import P.MilnorWoodMethod.RootMonodromy.ColExp
import P.MilnorWoodMethod.RootMonodromy.DifferentiableAt2
import P.MilnorWoodMethod.RootMonodromy.ColCol
import P.MilnorWoodMethod.RootMonodromy.BallBallMembership
import P.MilnorWoodMethod.RootMonodromy.HopenSeparable
import P.MilnorWoodMethod.RootMonodromy.FieldIdentity
import P.MilnorWoodMethod.RootMonodromy.HopenHh
import P.MilnorWoodMethod.RootMonodromy.FilterUpwardsBallPos
import P.MilnorWoodMethod.RootMonodromy.EpsilonEpsilonSpec
import P.MilnorWoodMethod.RootMonodromy.CharZeroRingHom
import P.MilnorWoodMethod.RootMonodromy.PowGt
import P.MilnorWoodMethod.RootMonodromy.TowerConstants
import P.MilnorWoodMethod.RootMonodromy.SeparableHprod
import P.MilnorWoodMethod.RootMonodromy.SeparableInlPos
import P.MilnorWoodMethod.RootMonodromy.HdimLeSeparable
import P.MilnorWoodMethod.RootMonodromy.OrderFilterMvPolynomial
import P.MilnorWoodMethod.RootMonodromy.OrderFilterSeparated
import P.MilnorWoodMethod.RotationNumberBounds.PreSurj
import P.MilnorWoodMethod.RotationNumberBounds.HconvHdisc
import P.MilnorWoodMethod.RotationNumberBounds.ContinuousIffContinuousAtIsOpen
import P.MilnorWoodMethod.RootMonodromy.HmonicFinOneEqZero
import P.MilnorWoodMethod.RootMonodromy.CurvesCondition8
import P.MilnorWoodMethod.RootMonodromy.CurvesCondition3
import P.MilnorWoodMethod.RootMonodromy.HLdefContinuous
import P.MilnorWoodMethod.RootMonodromy.CurvesCondition6
import P.MilnorWoodMethod.RootMonodromy.CurvesCondition
import P.MilnorWoodMethod.RootMonodromy.CurvesCondition10
import P.MilnorWoodMethod.RootMonodromy.CurvesCondition9
import P.MilnorWoodMethod.RootMonodromy.ProdIdentitySeparable2
import P.MilnorWoodMethod.RootMonodromy.CurvesCondition11
import P.MilnorWoodMethod.RootMonodromy.Hcount
import P.MilnorWoodMethod.RootMonodromy.CurvesCondition12
import P.MilnorWoodMethod.RootMonodromy.CurvesConditionPos
import P.MilnorWoodMethod.RootMonodromy.FilterTopCurvesCondition
import P.MilnorWoodMethod.RootMonodromy.CurvesCondition5
import P.MilnorWoodMethod.RootMonodromy.CurvesCondition7
import P.MilnorWoodMethod.RootMonodromy.CurvesCondition2
import P.MilnorWoodMethod.RootMonodromy.CurvesCondition4
import P.MilnorWoodMethod.RootMonodromy.PosExp
import P.MilnorWoodMethod.RootMonodromy.AnalyticAt
import P.MilnorWoodMethod.RootMonodromy.FactorialHgood

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition

theorem filterInProof_2 : BirationalData where
  curvesCondition := curvesCondition_23
  curvesCondition_4 := curvesCondition_27
  curvesCondition_8 := hLdefContinuous
  curvesCondition_6 := curvesCondition_24
  curvesCondition_5 := curvesCondition_16
  curvesCondition_17 := curvesCondition_26
  curvesCondition_13 := curvesCondition_14
  curvesCondition_3 := prodIdentitySeparable_2
  curvesCondition_10 := curvesCondition_15
  curvesCondition_2 := hcountInProof
  curvesCondition_7 := curvesCondition_20
  nestedInProof_16 := curvesConditionPos
  nestedInProof_17 := filterTopCurvesCondition
  curvesCondition_12 := curvesCondition_25
  curvesCondition_11 := curvesCondition_19
  curvesCondition_21 := curvesCondition_28
  curvesCondition_22 := curvesCondition_18
  numDen_4 := posExp
  curvesCondition_9 := analyticAtInProof_40
  filterTop_4 := factorialHgood

theorem fieldEqCorollaries : CurvesImpl := by
  have orderFilter := TranspositionSystemsProof.orderFilter
  have nestedInProof_7 := Order.filterInProof_2.nestedInProof_7
  have normalFormInProof := Order.filterInProof_2.normalFormInProof
  have normalFormInProof_2 := Order.filterInProof_2.normalFormInProof_2
  have nestedInProof_5 := RootMonodromy.oneIdentityIsomorphic nestedInProof_7
  have neZeroKer := RootMonodromy.permMulAut normalFormInProof normalFormInProof_2
  have nestedInProof := RootMonodromy.prodIdentityInjective
  have nestedInProof_14 := RootMonodromy.liftHlift neZeroKer nestedInProof
  have matrixInProof_75 := RootMonodromy.cIdentityFilter
  have nestedInProof_15 := RootMonodromy.colExp
  have filterInProof_8 := RootMonodromy.differentiableAtInProof_6 nestedInProof
  have nested := RootMonodromy.monoInProof_14 nestedInProof_5 nestedInProof matrixInProof_75 nestedInProof_15
  have infinity := RootMonodromy.ballBallMembership nestedInProof
  have nestedInProof_2 := RootMonodromy.hopenSeparable nestedInProof infinity
  have frameCondition := RootMonodromy.fieldIdentity_7 infinity nestedInProof_2
  have nestedInProof_10 := RootMonodromy.hopenHh nestedInProof_2
  have infinityInProof_2 := RootMonodromy.filterUpwardsBallPos nestedInProof_2 nestedInProof_10
  have infinityInProof := RootMonodromy.epsilonEpsilonSpec_2 nestedInProof_2 nestedInProof_10
  have nestedInProof_4 := RootMonodromy.charZeroRingHom nestedInProof
  have nestedInProof_3 := RootMonodromy.powGt_29
  have nestedInProof_11 := RootMonodromy.towerConstants_5
  have nestedInProof_13 := RootMonodromy.separableHprod orderFilter nestedInProof_2 nestedInProof_10 infinityInProof_2
  have nestedInProof_6 := RootMonodromy.separableInlPos orderFilter nestedInProof nestedInProof_2 nestedInProof_10 infinityInProof_2
  have mvPolynomialInProof_64 := RootMonodromy.hdimLeSeparable nestedInProof_2
  have separated := RootMonodromy.orderFilterMvPolynomial orderFilter nestedInProof nestedInProof_2 nestedInProof_10 infinityInProof_2 infinityInProof mvPolynomialInProof_64
  have nestedInProof_12 := RootMonodromy.orderFilterSeparated orderFilter nestedInProof_6 separated
  have orderInProof_18 := CoeffCondition.preSurj
  have nestedInProof_9 := CoeffCondition.hconvHdisc nestedInProof_7 orderInProof_18
  have nestedInProof_8 := CoeffCondition.continuousIffContinuousAtIsOpen
  exact ⟨orderFilter, nestedInProof_7, nestedInProof_5, nestedInProof, nestedInProof_14, matrixInProof_75, nestedInProof_15, filterInProof_8, nested, nestedInProof_2,
    frameCondition, nestedInProof_10, nestedInProof_4, nestedInProof_3, nestedInProof_11, nestedInProof_13, nestedInProof_6, nestedInProof_12, nestedInProof_9, nestedInProof_8⟩

theorem bGt_4 (bGt : ModelCondition) : TopologicalSpaceContinuousOn := RootMonodromy.hmonicFinOneEqZero bGt fieldEqCorollaries.nestedInProof_2

theorem filterTop_4 : TopologicalSpaceIsPreconnected := filterInProof_2.top fieldEqCorollaries TranspositionSystemsProof.filterTop_3

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
