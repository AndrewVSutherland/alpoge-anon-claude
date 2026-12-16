module
public import P.DiophantineApplications.PowerFreeValueDensities.PowerFreeShortIntervalBound

@[expose] public section

namespace Corollaries.PowerFreeValues

theorem hrootsHtail (hrootsInProof_8 : CastRingHomSeparableCondition_50)
    (hroots : PrimeDerivativeCondition) (hmid : DerivativePolynomialCondition) (hSumEqZero : IocRangeCondition)
    (hbounds : CoeffNatDegreeCondition_2) (hsep : CastRingHomSeparableCondition_37)
    (expInProof_151 : CorollariesUpdateConditionCondition_25) (hboundsInProof : CorollariesUpdateConditionCondition_24)
    (factorialCondition_15 : IocRangeCondition_2) (htail : CorollariesUpdateConditionCondition_5)
    (htop : CorollariesUpdateConditionCondition_12) : CorollariesUpdateConditionCondition_19 :=
  htop (hboundsInProof hrootsInProof_8 hroots) factorialCondition_15 (htail hrootsInProof_8 hmid hSumEqZero (expInProof_151 hbounds hsep))

theorem hrootsInProof_2 (hrootsInProof_8 : CastRingHomSeparableCondition_50)
    (hroots : PrimeDerivativeCondition) (hlowImpl : CorollariesUpdateConditionCondition_22) :
    CastRingHomSeparableCondition_21 :=
  hlowImpl hrootsInProof_8 hroots

theorem corollariesUpdateCondition_36 (hEqInProof_42 : CorollariesUpdateConditionCondition_19)
    (hlowImpl : CastRingHomSeparableCondition_21) (hMatrixBound : CorollariesUpdateConditionCondition_23) :
    CorollariesUpdateConditionCondition_10 :=
  hMatrixBound hEqInProof_42 hlowImpl

theorem corollariesUpdateCondition_35 (hEqInProof_42 : CorollariesUpdateConditionCondition_19)
    (hvalImpl : RangeFilterPolynomialCondition) (hsq : CorollariesUpdateConditionCondition_20) :
    CorollariesUpdateConditionCondition_6 :=
  hsq hEqInProof_42 hvalImpl

theorem corollariesUpdateCondition_37 (hsq : CorollariesUpdateConditionCondition_6)
    (honeImpl : CorollariesUpdateConditionCondition_27) : CorollariesUpdateConditionCondition_28 :=
  honeImpl hsq

end Corollaries.PowerFreeValues
