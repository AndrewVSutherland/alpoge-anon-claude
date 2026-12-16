module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3

@[expose] public section

namespace Corollaries.PowerFreeValues

theorem hbaseSucc (hprodImpl : MvPolynomialCondition_8) (helimInProof_7 : MvPolynomialCondition_23)
    (pairInProof_27 : CorollariesUpdateConditionCondition_26) (helim : CorollariesUpdateConditionCondition_21)
    (helimInProof_2 : MvPolynomialTotalDegreeCondition_42) (hprimes : CorollariesUpdateConditionCondition_29)
    (hbase : CorollariesUpdateConditionCondition_17) (hstepImpl : CorollariesUpdateConditionCondition_18) :
    CorollariesUpdateConditionCondition_33 := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih => exact hstepImpl (helim hprodImpl helimInProof_7 (pairInProof_27 hprodImpl)) (hprimes helimInProof_2) n ih

theorem hbaseSucc_2 (mvPolynomialOptionEquivPolynomial : CorollariesUpdateConditionCondition_33) (hprodImpl : MvPolynomialCondition_8)
    (helimInProof_7 : MvPolynomialCondition_23) (helimInProof_3 : CorollariesUpdateConditionCondition_8) (oneLeExpExp : NumberFieldNatDegreeCondition_4)
    (hdisc : NumberFieldNatDegreeCondition_6) (hEqInProof_42 : CorollariesUpdateConditionCondition_11)
    (helimInProof_6 : CorollariesUpdateConditionCondition_15) (hmid : DerivativePolynomialCondition) (hSumEqZero : IocRangeCondition)
    (hMulLeAdd_2 : NumberFieldPrimeCondition_7) (isAbovePlace_4 : PrimeLeadingCoeffCondition) (helimInProof_5 : CorollariesUpdateConditionCondition_31)
    (hsep : CorollariesUpdateConditionCondition_32) (hbase : CorollariesUpdateConditionCondition_13) (hstepImpl : CorollariesUpdateConditionCondition_7) :
    CorollariesUpdateConditionCondition_34 := by
  intro C hC n
  induction n with
  | zero => exact hbase C
  | succ n ih =>
    exact hstepImpl C mvPolynomialOptionEquivPolynomial
      (helimInProof_6 C hmid hSumEqZero (hEqInProof_42 C hMulLeAdd_2 isAbovePlace_4 (helimInProof_3 C hC) oneLeExpExp hdisc))
      (helimInProof_5 helimInProof_7) (hsep hprodImpl) n ih

theorem hbaseSuccHprod (hprodImpl : MvPolynomialCondition_8) (helimInProof_7 : MvPolynomialCondition_23)
    (pairInProof_27 : CorollariesUpdateConditionCondition_26) (helim : CorollariesUpdateConditionCondition_21)
    (helimInProof_2 : MvPolynomialTotalDegreeCondition_42) (hprimes : CorollariesUpdateConditionCondition_29)
    (hbase : CorollariesUpdateConditionCondition_17) (hstepImpl : CorollariesUpdateConditionCondition_18)
    (helimInProof_3 : CorollariesUpdateConditionCondition_8) (oneLeExpExp : NumberFieldNatDegreeCondition_4)
    (hdisc : NumberFieldNatDegreeCondition_6) (hEqInProof_42 : CorollariesUpdateConditionCondition_11)
    (helimInProof_6 : CorollariesUpdateConditionCondition_15) (hmid : DerivativePolynomialCondition) (hSumEqZero : IocRangeCondition)
    (hMulLeAdd_2 : NumberFieldPrimeCondition_7) (isAbovePlace_4 : PrimeLeadingCoeffCondition) (helimInProof_5 : CorollariesUpdateConditionCondition_31)
    (hsep : CorollariesUpdateConditionCondition_32) (helimInProof_8 : CorollariesUpdateConditionCondition_13)
    (helimInProof_4 : CorollariesUpdateConditionCondition_7) (helimInProof : MvPolynomialIccFilterCondition)
    (hres : MvPolynomialIccCondition_2) (hper : FilterCardCondition) (htop : CorollariesUpdateConditionCondition_16) :
    CorollariesUpdateConditionCondition_9 :=
  htop hres hper helimInProof
    (hbaseSucc_2
      (hbaseSucc hprodImpl helimInProof_7 pairInProof_27 helim helimInProof_2 hprimes hbase hstepImpl)
      hprodImpl helimInProof_7 helimInProof_3 oneLeExpExp hdisc hEqInProof_42 helimInProof_6 hmid hSumEqZero hMulLeAdd_2 isAbovePlace_4 helimInProof_5 hsep
      helimInProof_8 helimInProof_4)

end Corollaries.PowerFreeValues
