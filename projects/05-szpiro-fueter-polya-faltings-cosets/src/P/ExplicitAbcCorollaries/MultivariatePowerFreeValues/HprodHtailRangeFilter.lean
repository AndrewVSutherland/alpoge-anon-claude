module
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.HprodHtail
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.TendstoAtTopCiInfAntitoneNatOfSucc
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.RangeFilter
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.SubGtIcc
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.MetricTendstoAtTop
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.IsLocalizationIntegerNormalization
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.PrimePrimeIffPrimeInt
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.HrootsRange
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.IocHMdef
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CastRingHomAlgebraMap
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.HfAlgebraMap
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.MaxHX
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.RangeFilterProdNonneg
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.UnfoldRange
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.Htail2
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.EvalNotInfinite
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CastRingHomSeparable
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.TotalDegreeCastNonneg
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.MvPolynomialFinSuccEquiv
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CoeffPush
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.UnivSup
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.HstepSucc
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.HxdefDerivative
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.PrimeAeval
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.RangeSeparable
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.LogHcoeff
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.HcoefLeadingCoeff
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.HRootHc
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.HJdefLeTrans
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.StrongNormalizationMonoidMv
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.HprimFractionRing
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.Hprim
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.HstepSucc2
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.Htail

@[expose] public section

namespace Corollaries

theorem hprodHtailRangeFilter_2 (h : CastRingHomSeparableCondition_7) :
    CastRingHomSeparableCondition_24 :=
  hprodHtail tendstoAtTopCiInfAntitoneNatOfSucc rangeFilter_16
    subGtIcc metricTendstoAtTop isLocalizationIntegerNormalization_2 primePrimeIffPrimeInt
    hrootsRange iocHMdef castRingHomAlgebraMap
    hfAlgebraMap maxHX htailInProof_2 h

theorem hrootsInProof_3 : CastRingHomSeparableCondition_14 :=
  hrootsInProof_4 isLocalizationIntegerNormalization_2 primePrimeIffPrimeInt
    rangeFilterProdNonneg

theorem hrootsInProof_7 (h : CastRingHomSeparableCondition_7) :
    CastRingHomSeparableCondition_39 :=
  corollariesInProof_239 (fun h' => hprodHtailRangeFilter_2 h')
    hrootsInProof_3 evalNotInfinite h

theorem unfoldRange_4 (h : CastRingHomSeparableCondition_7) :
    IocFilterCondition :=
  corollariesInProof_333 (fun h' => hprodHtailRangeFilter_2 h')
    unfoldRange castRingHomSeparable_2 h

theorem hprodHtailRangeFilter (h : SeparableCondition) : MvPolynomialSquarefreeCondition_3 :=
  hprodHtail_2 tendstoAtTopCiInfAntitoneNatOfSucc rangeFilter_16
    subGtIcc metricTendstoAtTop isLocalizationIntegerNormalization_2 primePrimeIffPrimeInt
    hrootsRange iocHMdef totalDegreeCastNonneg
    mvPolynomialFinSuccEquiv_2 coeffPush_3 univSup_14
    hstepSucc_2 hxdefDerivative primeAeval
    rangeSeparable logHcoeff hcoefLeadingCoeff_2
    hRootHc hJdefLeTrans strongNormalizationMonoidMv
    hprimFractionRing hprimInProof_3 hstepSucc
    htailInProof h

end Corollaries
