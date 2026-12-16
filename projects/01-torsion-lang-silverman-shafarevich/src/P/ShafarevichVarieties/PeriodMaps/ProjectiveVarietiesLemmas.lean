import P.ShafarevichVarieties.HolomorphicMaps.SubmoduleZMod
import P.ShafarevichVarieties.PeriodMaps.BaseIsOpen
import P.ShafarevichVarieties.PeriodMaps.ChartAtFinProdFinEquiv
import P.ShafarevichVarieties.PeriodMaps.ConePtsMap
import P.ShafarevichVarieties.PeriodMaps.DataCondition
import P.ShafarevichVarieties.PeriodMaps.AnalyticAtConeMap
import P.ShafarevichVarieties.PeriodMaps.CenterInvariantMatrixMap
import P.ShafarevichVarieties.PeriodMaps.TopMap
import P.ShafarevichVarieties.PeriodMaps.TopMap2
import P.ShafarevichVarieties.PeriodMaps.TopPatchMap
import P.ShafarevichVarieties.PeriodMaps.EvalContinuousAtMap
import P.ShafarevichVarieties.PeriodMaps.IsUnitNonsingInvDetIsUnitMap
import P.ShafarevichVarieties.PeriodMaps.EvalAnalyticAtMap
import P.ShafarevichVarieties.PeriodMaps.EtaleCoordinatesElimGtMap
import P.ShafarevichVarieties.PeriodMaps.CenterInvariant
import P.ShafarevichVarieties.PeriodMaps.OfFnLinearIsometry
import P.ShafarevichVarieties.PeriodMaps.DataConditionGt3
import P.ShafarevichVarieties.PeriodMaps.DataConditionGtConst
import P.ShafarevichVarieties.PeriodMaps.DataConditionGt2
import P.ShafarevichVarieties.PeriodMaps.DataConditionGt
import P.ShafarevichVarieties.PeriodMaps.ConstantZeroElimMonoGt

namespace ProjectiveVarieties

theorem Hodge.cardConditionDataCondition : Hodge.CardConditionDataConditionAnalytic where
  SubalgebraAddBoundMatrixIdentityData := Hodge.baseIsOpen
  SubmoduleMatrixCondition_2 := Hodge.memChartSourcePtsMap
  DerivationMvPowerSeriesCondition := Hodge.conePtsMap
  CardCondition_7 := Hodge.dataCondition_3
  hMap_124 := Hodge.analyticAtConeMap
  hMap_72 := Hodge.centerInvariantMatrixMap
  hasSumTerm := Hodge.topMapInProof_2
  ContainsSpecialLinearCardCondition_8 := Hodge.topMapInProof
  ContainsSpecialLinearCardCondition_11 := Hodge.topPatchMap
  MvPolynomialContainsSpecialLinear := Hodge.evalContinuousAtMap
  ContainsSpecialLinearCondition_4 := Hodge.isUnitNonsingInvDetIsUnitMap
  hMap_21 := Hodge.evalAnalyticAtMap
  hMap_94 := Hodge.etaleCoordinatesElimGtMap
  hMap_102 := Hodge.elimMonoMap
  hDataConditionGtPolynomialIdentity := Hodge.dataConditionGtPolynomialIdentity
  hDataConditionGt_2 := Hodge.dataConditionGt_2
  hDataConditionGtConst := Hodge.dataConditionGtConst
  hDataConditionGt_3 := Hodge.dataConditionGt_3
  hDataConditionGt := Hodge.dataConditionGt
  dataCondition := Hodge.constantZeroElimMonoGt

theorem hvImpl : ArithmeticUnivCondition := Hodge.cardConditionDataCondition.hvImpl Hodge.submoduleZModProjectiveVarieties Hodge.submoduleZMod_86

end ProjectiveVarieties
