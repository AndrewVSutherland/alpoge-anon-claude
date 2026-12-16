import P.MilnorWoodMethod.HurwitzSystems.OrderFilter
import P.MilnorWoodMethod.RotationNumberBounds.FactorialConditionMonicCondition
import P.MilnorWoodMethod.RootMonodromy.FactorialEqEmptyOrNonempty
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
import P.MilnorWoodMethod.RootMonodromy.HmonicFinOneEqZero
import P.MilnorWoodMethod.RootMonodromy.PowGt
import P.MilnorWoodMethod.RootMonodromy.TowerConstants
import P.MilnorWoodMethod.RootMonodromy.SeparableHprod
import P.MilnorWoodMethod.RootMonodromy.PathCross
import P.MilnorWoodMethod.RootMonodromy.CarryGroup
import P.MilnorWoodMethod.RootMonodromy.ProdIdentitySeparable
import P.MilnorWoodMethod.RootMonodromy.SeparableInlPos
import P.MilnorWoodMethod.RootMonodromy.MatrixCol
import P.MilnorWoodMethod.RootMonodromy.HdimLeSeparable
import P.MilnorWoodMethod.RootMonodromy.OrderFilterMvPolynomial
import P.MilnorWoodMethod.RootMonodromy.OrderFilterSeparated
import P.MilnorWoodMethod.RootMonodromy.PosHO
import P.MilnorWoodMethod.RootMonodromy.HnormHmonomial
import P.MilnorWoodMethod.RootMonodromy.SubgroupZModHcusp
import P.MilnorWoodMethod.RootMonodromy.OrderFilterFilter
import P.MilnorWoodMethod.RootMonodromy.HcuspAnalyticAt
import P.MilnorWoodMethod.RootMonodromy.FactorialHgood2

namespace Arithmetic.MilnorWood.RootMonodromy

theorem filterInProof_2 : BirationalData where
  nestedInProof_5 := oneIdentityIsomorphic
  neZeroKer := permMulAut
  nestedInProof := prodIdentityInjective
  nestedInProof_14 := liftHlift
  matrixInProof_75 := cIdentityFilter
  nestedInProof_15 := colExp
  filterInProof_8 := differentiableAtInProof_6
  nested := monoInProof_14
  infinity := ballBallMembership
  nestedInProof_2 := hopenSeparable
  frameCondition := fieldIdentity_7
  nestedInProof_10 := hopenHh
  infinityInProof_2 := filterUpwardsBallPos
  infinityInProof := epsilonEpsilonSpec_2
  nestedInProof_4 := charZeroRingHom
  bGt_4 := hmonicFinOneEqZero
  nestedInProof_3 := powGt_29
  nestedInProof_11 := towerConstants_5
  nestedInProof_13 := separableHprod
  infinityInProof_7 := pathCross
  infinityInProof_4 := carryGroup
  subgroupZMod_16 := prodIdentitySeparable
  nestedInProof_6 := separableInlPos
  infinityInProof_6 := matrixCol
  mvPolynomialInProof_64 := hdimLeSeparable
  separated := orderFilterMvPolynomial
  nestedInProof_12 := orderFilterSeparated
  infinityInProof_3 := posHO
  infinityInProof_11 := hnormHmonomial
  infinityInProof_10 := subgroupZModHcusp
  infinityInProof_9 := orderFilterFilter
  infinityInProof_5 := hcuspAnalyticAt
  infinityInProof_8 := factorialHgood_2

theorem filterInProof_8 : AnalyticAtSeparableCondition := filterInProof_2.filterInProof_8 filterInProof_2.nestedInProof

theorem bGt_4 (bGt : ModelCondition) : TopologicalSpaceContinuousOn :=
  filterInProof_2.bGt_4 bGt (filterInProof_2.nestedInProof_2 filterInProof_2.nestedInProof (filterInProof_2.infinity filterInProof_2.nestedInProof))

theorem filterOrder (bGt : ModelCondition) : TopologicalSpaceIsPreconnected_3 := by
  have nestedInProof_5 : TopologicalSpaceContinuousCondition := filterInProof_2.nestedInProof_5 Order.filterInProof_2.nestedInProof_7
  have neZeroKer : RealCondition := filterInProof_2.neZeroKer Order.filterInProof_2.normalFormInProof Order.filterInProof_2.normalFormInProof_2
  have nestedInProof : MonicNatDegreeCondition := filterInProof_2.nestedInProof
  have nestedInProof_14 : ArithmeticCondition_133 := filterInProof_2.nestedInProof_14 neZeroKer nestedInProof
  have matrixInProof_75 : PrimeSubfieldCondition := filterInProof_2.matrixInProof_75
  have nestedInProof_15 : ColContinuousCondition := filterInProof_2.nestedInProof_15
  have filterInProof_8 : AnalyticAtSeparableCondition := filterInProof_2.filterInProof_8 nestedInProof
  have nested : AnalyticAtInjectiveCondition_3 := filterInProof_2.nested nestedInProof_5 nestedInProof matrixInProof_75 nestedInProof_15
  have infinity : ContinuousContinuousOnCondition := filterInProof_2.infinity nestedInProof
  have nestedInProof_2 : TopBotFinrankBoundBotData := filterInProof_2.nestedInProof_2 nestedInProof infinity
  have frameCondition : FrameCondition_3 := filterInProof_2.frameCondition infinity nestedInProof_2
  have nestedInProof_10 : FrameIccCondition := filterInProof_2.nestedInProof_10 nestedInProof_2
  have infinityInProof_2 : FrameIooCondition := filterInProof_2.infinityInProof_2 nestedInProof_2 nestedInProof_10
  have infinityInProof : FrameIooCondition_2 := filterInProof_2.infinityInProof nestedInProof_2 nestedInProof_10
  have nestedInProof_4 : ScaleAlgebraMapCondition := filterInProof_2.nestedInProof_4 nestedInProof
  have nestedInProof_3 : TopologicalSpaceTowerConstants := filterInProof_2.nestedInProof_3
  have nestedInProof_11 : TopologicalSpaceTowerConstants_2 := filterInProof_2.nestedInProof_11
  have nestedInProof_13 : FrameValuationConditionCondition := filterInProof_2.nestedInProof_13 TranspositionSystems.orderFilter nestedInProof_2 nestedInProof_10 infinityInProof_2
  have infinityInProof_7 : NullConditionAevalIdentityCondition := filterInProof_2.infinityInProof_7 TranspositionSystems.orderFilter nestedInProof_2 nestedInProof_10
  have infinityInProof_4 : ValuationConditionCondition_10 := filterInProof_2.infinityInProof_4 TranspositionSystems.orderFilter Order.filterInProof_2.nestedInProof_7 infinityInProof_7
  have subgroupZMod_16 : EvalIffExpCondition := filterInProof_2.subgroupZMod_16 nestedInProof nestedInProof_2 nestedInProof_4
  have nestedInProof_6 : ValuationConditionColCondition := filterInProof_2.nestedInProof_6 TranspositionSystems.orderFilter nestedInProof nestedInProof_2 nestedInProof_10 infinityInProof_2
  have infinityInProof_6 : ValuationConditionColCondition_2 := filterInProof_2.infinityInProof_6 matrixInProof_75
  have mvPolynomialInProof_64 : IsOpenValuationConditionCondition := filterInProof_2.mvPolynomialInProof_64 nestedInProof_2
  have separated : SpaceMvPolynomialCondition := filterInProof_2.separated
    TranspositionSystems.orderFilter nestedInProof nestedInProof_2 nestedInProof_10 infinityInProof_2 infinityInProof mvPolynomialInProof_64
  have nestedInProof_12 : ContinuousAtValuationCondition := filterInProof_2.nestedInProof_12 TranspositionSystems.orderFilter nestedInProof_6 separated
  have infinityInProof_3 : ContinuousConditionCondition := filterInProof_2.infinityInProof_3
    TranspositionSystems.orderFilter nestedInProof_5 nestedInProof_4 nestedInProof_3 infinityInProof_7 subgroupZMod_16 nestedInProof_6 infinityInProof_6
  have infinityInProof_11 : ContinuousValuationCondition := filterInProof_2.infinityInProof_11 nestedInProof nestedInProof_3 (CoeffCondition.factorialConditionMonicCondition bGt).orderInProof_22 (CoeffCondition.factorialConditionMonicCondition bGt).family infinityInProof_3
  have infinityInProof_10 : AnalyticAtEvalIffCondition := filterInProof_2.infinityInProof_10
    nestedInProof_5 nestedInProof matrixInProof_75 nestedInProof_15 nestedInProof_4 nestedInProof_3 subgroupZMod_16 nestedInProof_6 infinityInProof_6 nestedInProof_12
  have infinityInProof_9 : AnalyticAtValuationCondition := filterInProof_2.infinityInProof_9
    TranspositionSystems.orderFilter nestedInProof_5 filterInProof_8 nested nestedInProof_4 nestedInProof_3 subgroupZMod_16 nestedInProof_6
  have infinityInProof_5 : ValuationConditionContinuousAt := filterInProof_2.infinityInProof_5
    nestedInProof_4 nestedInProof_3 infinityInProof_3 infinityInProof_11 infinityInProof_10 infinityInProof_9
  have infinityInProof_8 : TopologicalSpaceIsPreconnected_2 := filterInProof_2.infinityInProof_8
    nestedInProof_14 frameCondition nestedInProof_13 nestedInProof_11 infinityInProof_4 infinityInProof_5
  exact factorialEqEmptyOrNonempty nestedInProof_14 frameCondition nestedInProof_13 nestedInProof_11 infinityInProof_4 infinityInProof_5 infinityInProof_8

end Arithmetic.MilnorWood.RootMonodromy
