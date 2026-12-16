module
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CorollariesCondition

@[expose] public section

namespace Corollaries

theorem hprodHtail (hprodImpl : MvPolynomialTendstoCondition)
    (hrootsInProof_9 : MvPolynomialIccCondition_2) (hper : FilterCardCondition) (factorialCondition_15 : CorollariesUpdateConditionCondition_2)
    (hrootsInProof_8 : IsDomainIsFractionRingCondition_2) (hroots : PrimeDerivativeCondition) (hmid : CorollariesCondition_31)
    (hSumEqZero : IocRangeCondition) (expInProof_151 : CorollariesUpdateConditionCondition) (htail : CorollariesUpdateConditionCondition_3)
    (hrootsInProof_10 : MvPolynomialCondition_20) (htop : CorollariesCondition_150) :
    CorollariesUpdateConditionCondition_30 := fun hradImpl =>
  htop (factorialCondition_15 hprodImpl hrootsInProof_9 hper) hrootsInProof_10 (htail hrootsInProof_8 (hmid hroots) hSumEqZero (expInProof_151 hradImpl))

theorem hrootsInProof_4 (hrootsInProof_8 : IsDomainIsFractionRingCondition_2)
    (hroots : PrimeDerivativeCondition) (hpos : CorollariesUpdateConditionCondition_4) :
    CastRingHomSeparableCondition_14 :=
  hpos hrootsInProof_8 hroots

theorem corollariesInProof_239 (hEqInProof_42 : CorollariesUpdateConditionCondition_30)
    (hpos : CastRingHomSeparableCondition_14) (hinf : CorollariesCondition_240) :
    CorollariesUpdateConditionCondition_14 := fun hradImpl =>
  hinf (hEqInProof_42 hradImpl) hpos

theorem corollariesInProof_333 (hEqInProof_42 : CorollariesUpdateConditionCondition_30)
    (hvalImpl : RangeFilterPolynomialCondition) (hsq : CorollariesCondition_254) :
    CorollariesCondition_86 := fun hradImpl =>
  hsq (hEqInProof_42 hradImpl) hvalImpl

theorem hprodHtail_2 (hprodImpl : MvPolynomialTendstoCondition)
    (hrootsInProof_9 : MvPolynomialIccCondition_2) (hper : FilterCardCondition) (factorialCondition_15 : CorollariesUpdateConditionCondition_2)
    (hrootsInProof_8 : IsDomainIsFractionRingCondition_2) (hroots : PrimeDerivativeCondition) (hmid : CorollariesCondition_31)
    (hSumEqZero : IocRangeCondition) (helimInProof_2 : MvPolynomialPrimeCondition_7) (helim : MvPolynomialRenameCondition_2)
    (hrootsInProof_13 : CorollariesCondition_84) (hstepImpl : CorollariesCondition_64)
    (hrootsInProof_12 : CorollariesCondition_71) (hMulLeAdd_2 : NumberFieldPrimeCondition_7)
    (isAbovePlace_4 : PrimeLeadingCoeffCondition) (hrootsInProof_11 : SeparableConditionCondition) (carrierInProof_15 : NumberFieldAevalCondition)
    (hOneGt : NumberFieldNatDegreeCondition_3) (hEqInProof_42 : CorollariesCondition_59)
    (helimInProof_6 : CorollariesCondition_91) (helimInProof_5 : MvPolynomialSquarefreeCondition_2)
    (hsep : CorollariesCondition_63) (helimInProof_4 : CorollariesCondition_75)
    (htail : CorollariesCondition_53) (htop : CorollariesCondition_144) :
    SeparableConditionCondition_2 := fun hLogBound_36 =>
  htop (factorialCondition_15 hprodImpl hrootsInProof_9 hper)
    (htail (helimInProof_4 (hrootsInProof_12 (hstepImpl helim (hrootsInProof_13 helimInProof_2)))
      (helimInProof_6 (hmid hroots) hSumEqZero
        (hEqInProof_42 hMulLeAdd_2 isAbovePlace_4 (hrootsInProof_11 hLogBound_36) carrierInProof_15 hOneGt))
      helimInProof_5 (hsep hrootsInProof_8)))

end Corollaries
