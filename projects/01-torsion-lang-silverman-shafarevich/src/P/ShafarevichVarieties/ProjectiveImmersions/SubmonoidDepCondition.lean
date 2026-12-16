import P.ShafarevichVarieties.HarmonicForms.MatrixAckMembership
import P.ShafarevichVarieties.PeriodMaps.ContDiffAtContDiffAtPi
import P.ShafarevichVarieties.HolomorphicMaps.MapSourceEventuallyNhds
import P.ShafarevichVarieties.ProjectiveImmersions.SmoothCanonical
import P.ShafarevichVarieties.ProjectiveImmersions.IdealMembershipOpens
import P.ShafarevichVarieties.ProjectiveImmersions.SubtypeConeMap
import P.ShafarevichVarieties.ProjectiveImmersions.SourceC
import P.ShafarevichVarieties.ProjectiveImmersions.FderivRestrictScalarsEventuallyAnalyticAt
import P.ShafarevichVarieties.ProjectiveImmersions.WithTopLeTop
import P.ShafarevichVarieties.ProjectiveImmersions.HAElimNhdsSubcover
import P.ShafarevichVarieties.ProjectiveImmersions.Isomorphic
import P.ShafarevichVarieties.ProjectiveImmersions.ChartAtSelfOfNhds
import P.ShafarevichVarieties.ProjectiveImmersions.FderivSelfOfNhds
import P.ShafarevichVarieties.ProjectiveImmersions.ArithmeticAction
import P.ShafarevichVarieties.PeriodMaps.LinesCompAdd
import P.ShafarevichVarieties.ProjectiveImmersions.Clear
import P.ShafarevichVarieties.ProjectiveImmersions.ChartAtFderiv
import P.ShafarevichVarieties.ProjectiveImmersions.Val
import P.ShafarevichVarieties.ProjectiveImmersions.MapTargetSelfOfNhds
import P.ShafarevichVarieties.ProjectiveImmersions.AddSubmonoidMap
import P.ShafarevichVarieties.ProjectiveImmersions.OverSpecMap
import P.ShafarevichVarieties.ProjectiveImmersions.V1InnerSelfEqNormSqToK
import P.ShafarevichVarieties.ProjectiveImmersions.ProjectiveVarietiesMap
import P.ShafarevichVarieties.ProjectiveImmersions.FinBasisEquivFunL

namespace ProjectiveVarieties

theorem Hodge.outSmoothCanonical : Hodge.SubmoduleZModSourceData_2 where
  xNeZeroIsHomogeneousXNotMem := by first | exact Hodge.monoContDiffAtPi | exact Hodge.monoContDiffAtPi HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  injectiveNeSubmatrix := by first | exact Hodge.monoFilterUpwards | exact Hodge.monoFilterUpwards HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  logLeSubmodule := by first | exact Hodge.smoothCanonical | exact Hodge.smoothCanonical HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  finitePlaceLeHeight := by first | exact Hodge.idealMembershipOpens | exact Hodge.idealMembershipOpens HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  aLeCard := by first | exact Hodge.subtypeConeMap | exact Hodge.subtypeConeMap HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  NumberFieldValuationCondition_3 := by first | exact Hodge.etaleCoordinatesChartAtMap | exact Hodge.etaleCoordinatesChartAtMap HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  submoduleZMod_5 := by first | exact Hodge.arithmeticCondition_15 | exact Hodge.arithmeticCondition_15 HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  sourceInProof_5 := by first | exact Hodge.withTopLeTop | exact Hodge.withTopLeTop HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  sourceInProof := by first | exact Hodge.hAElimNhdsSubcover | exact Hodge.hAElimNhdsSubcover HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_29 := by first | exact Hodge.keyIsOpenMap_2 | exact Hodge.keyIsOpenMap_2 HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_16 := by first | exact Hodge.projectiveVarieties_29 | exact Hodge.projectiveVarieties_29 HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_20 := by first | exact Hodge.toSubmoduleMap | exact Hodge.toSubmoduleMap HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_52 := by first | exact Hodge.mulVecMulVecNonsingInvMulMap | exact Hodge.mulVecMulVecNonsingInvMulMap HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_33 := by first | exact Hodge.instFamElimMonoMap | exact Hodge.instFamElimMonoMap HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_24 := by first | exact Hodge.matrixFderivMap | exact Hodge.matrixFderivMap HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_43 := by first | exact Hodge.factorialSqNonnegMap | exact Hodge.factorialSqNonnegMap HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_74 := by first | exact Hodge.memChartSourceSelfOfNhdsMap | exact Hodge.memChartSourceSelfOfNhdsMap HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_28 := by first | exact Hodge.coneSmulNeZeroMap | exact Hodge.coneSmulNeZeroMap HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_17 := by first | exact Hodge.addSubmonoidMapInProof | exact Hodge.addSubmonoidMapInProof HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_157 := by first | exact Hodge.overSpecMap | exact Hodge.overSpecMap HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_78 := by first | exact Hodge.injectiveIdentityProjectiveMap | exact Hodge.injectiveIdentityProjectiveMap HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  hMap_23 := by first | exact Hodge.projectiveVarietiesMap_4 | exact Hodge.projectiveVarietiesMap_4 HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  sourceInProof_2 := by first | exact Hodge.finBasisEquivFunL | exact Hodge.finBasisEquivFunL HdImpl.out.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2

theorem submonoidDepCondition : ProjectiveVarietiesCondition_4 1 0 :=
  Hodge.outSmoothCanonical.mvPolynomialIsHomogeneous_2 Hodge.matrixAckMembership.submonoidInProof Hodge.matrixAckMembership.C1 Hodge.matrixAckMembership.fEqFinrank Hodge.matrixAckMembership.IdealMvPolynomialCondition_5 Hodge.matrixAckMembership.OfFunCondition Hodge.matrixAckMembership.OfFunCondition_2 Hodge.matrixAckMembership.depCondition Hodge.matrixAckMembership.valuationSubringInProof_15

end ProjectiveVarieties
