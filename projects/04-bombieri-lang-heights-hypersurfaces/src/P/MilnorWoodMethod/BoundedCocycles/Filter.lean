import P.MilnorWoodMethod.BoundedCocycles.StarCondition
import P.MilnorWoodMethod.BoundedCocycles.UnfoldReduceIdentity
import P.MilnorWoodMethod.BoundedCocycles.LinearOrderLinearOrderOfSTO
import P.MilnorWoodMethod.BoundedCocycles.IsChainNil
import P.MilnorWoodMethod.BoundedCocycles.HcountCountable
import P.MilnorWoodMethod.BoundedCocycles.MulIdentity
import P.MilnorWoodMethod.BoundedCocycles.HsplitHl
import P.MilnorWoodMethod.BoundedCocycles.HunivEqUnivIffForall
import P.MilnorWoodMethod.BoundedCocycles.SwapIdentitySwap
import P.MilnorWoodMethod.BoundedCocycles.IsChainConsConsConsNeNil
import P.MilnorWoodMethod.BoundedCocycles.HstepPerm
import P.MilnorWoodMethod.BoundedCocycles.PermMulAut
import P.MilnorWoodMethod.BoundedCocycles.KerMulEquiv
import P.MilnorWoodMethod.BoundedCocycles.DualNumberUniv
import P.MilnorWoodMethod.BoundedCocycles.TopologicalSpaceNhdsIdentity
import P.MilnorWoodMethod.BoundedCocycles.ENNRealToReal
import P.MilnorWoodMethod.BoundedCocycles.ContDiffAtLog
import P.MilnorWoodMethod.BoundedCocycles.IsOpenNormPosIff
import P.MilnorWoodMethod.BoundedCocycles.IsEmptyOrNonemptyTsumEmpty
import P.MilnorWoodMethod.BoundedCocycles.IsOpenHasSum
import P.MilnorWoodMethod.BoundedCocycles.BGtInvPos
import P.MilnorWoodMethod.BoundedCocycles.FilterUpwardsImage
import P.MilnorWoodMethod.BoundedCocycles.NatDegree
import P.MilnorWoodMethod.BoundedCocycles.HcontMeasurable
import P.MilnorWoodMethod.BoundedCocycles.IsOpenFiniteToSet
import P.MilnorWoodMethod.BoundedCocycles.BGtTaylor
import P.MilnorWoodMethod.BoundedCocycles.Arithmetic
import P.MilnorWoodMethod.BoundedCocycles.BGtKey
import P.MilnorWoodMethod.BoundedCocycles.ToFunToLp
import P.MilnorWoodMethod.BoundedCocycles.LiftHS
import P.MilnorWoodMethod.BoundedCocycles.CharZeroAlgebraMap
import P.MilnorWoodMethod.BoundedCocycles.SpaceDistinctUnivDistinct
import P.MilnorWoodMethod.BoundedCocycles.SourceCondition
import P.MilnorWoodMethod.BoundedCocycles.LamCondition
import P.MilnorWoodMethod.BoundedCocycles.BGtElim
import P.MilnorWoodMethod.BoundedCocycles.BGtHK
import P.MilnorWoodMethod.BoundedCocycles.BorelGerm
import P.MilnorWoodMethod.BoundedCocycles.HboundCharZero
import P.MilnorWoodMethod.BoundedCocycles.SpecIdentityIsDiscreteValuation
import P.MilnorWoodMethod.BoundedCocycles.BGtFrame
import P.MilnorWoodMethod.BoundedCocycles.HrootsAevalIdentity
import P.MilnorWoodMethod.BoundedCocycles.HformRec
import P.MilnorWoodMethod.BoundedCocycles.CanTopMap
import P.MilnorWoodMethod.BoundedCocycles.LogDisjointUnion
import P.MilnorWoodMethod.BoundedCocycles.HconnSurj
import P.MilnorWoodMethod.BoundedCocycles.HtraceHconn
import P.MilnorWoodMethod.BoundedCocycles.HDrestrictContinuousDeriv
import P.MilnorWoodMethod.BoundedCocycles.BGtHconn
import P.MilnorWoodMethod.BoundedCocycles.HgaugeHconn
import P.MilnorWoodMethod.BoundedCocycles.BGtShrink
import P.MilnorWoodMethod.BoundedCocycles.BGtPull

namespace Arithmetic.MilnorWood.Order

theorem filterInProof_2 : BirationalData where
  starCondition := starCondition_2
  normalFormInProof_4 := unfoldReduceIdentity
  normalFormInProof_26 := linearOrderLinearOrderOfSTO
  normalForm := isChainNil
  branch := hcountCountable
  algebraMapMembership_9 := mulIdentity_618
  normalFormInProof_3 := hsplitHl
  normalFormInProof_23 := hunivEqUnivIffForall
  normalFormInProof := swapIdentitySwap
  normalFormInProof_9 := hrHw
  normalFormInProof_2 := hstepPerm
  normalFormInProof_25 := permMulAut_2
  residual := kerMulEquiv
  normalFormInProof_24 := dualNumberUniv
  nestedInProof_7 := topologicalSpaceNhdsIdentity
  normalFormInProof_17 := eNNRealToReal
  normFinrank := contDiffAtLog
  normalFormInProof_18 := isOpenNormPosIff
  normalFormInProof_13 := isEmptyOrNonemptyTsumEmpty
  normalFormInProof_20 := isOpenHasSum
  normalFormInProof_21 := bGtInvPos
  normalFormInProof_11 := filterUpwardsImage
  mass := natDegreeInProof_4
  normalFormInProof_10 := hcontMeasurable
  rangeInProof_9 := isOpenFiniteToSet
  normalFormInProof_5 := bGtTaylor
  partition := arithmeticInProof_82
  normalFormInProof_15 := bGtKey
  normalFormInProof_14 := toFunToLp
  normalFormInProof_22 := liftHS
  birationalInProof_2 := charZeroAlgebraMap
  normalFormInProof_19 := spaceDistinctUnivDistinct
  sourceCondition := sourceCondition_2
  lamCondition_5 := lamCondition_10
  corollariesInProof_12 := bGtElim
  signIdentityMatrix := bGtHK
  limit := borelGerm
  familiesInProof := hboundCharZero
  specIdentity := specIdentityIsDiscreteValuation
  normalFormInProof_16 := bGtFrame
  normalFormInProof_6 := hrootsAevalIdentity
  shrink := hformRec
  gauge := canTopMap
  connection := logDisjointUnion
  normalFormInProof_8 := hconnSurj
  posDefInProof_3 := htraceHconn
  normalFormInProof_7 := hDrestrictContinuousDeriv
  period := bGtHconn_2
  normalFormInProof_12 := hgaugeHconn_2
  rangeInProof_3 := bGtShrink
  normalFormInProof_27 := bGtPull

theorem filterInProof_49 : DualConditionLiftCondition := bGtNormalForm filterInProof_2

end Arithmetic.MilnorWood.Order
