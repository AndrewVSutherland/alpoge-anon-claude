module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticExplicitInequalities5
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.HprodPrimeFactors
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.NaturalRadicalLeRange
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.NaturalRadicalPrimeFactors
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.NatDegreeCastNonneg
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.RangeNonnegAbsOfNonneg
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.PolynomialMvPolynomial
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.IocNaturalRadical
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CastAbsOneLeAbs
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.HEvalPrime
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition5

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Arithmetic.IntegerAbcCorollaries

variable {T : ℕ → ℕ → ℕ}

theorem arithmeticExplicitInequalities_52 (hT : ArithmeticCondition_44 T) : CastRingHomSeparableCondition_30 (arithmeticExplicitInequalities_4 T) :=
  arithmeticExplicitInequalities_42 hT natDegreeCastNonneg

theorem factorialInProof_163 (hT : ArithmeticCondition_44 T) :
    NaturalRadicalIocCondition (factorialInProof_60 T) :=
  factorialInProof_159 hT natDegreeCastNonneg rangeNonnegAbsOfNonneg factorialCondition_10

theorem iocCondition (hT : ArithmeticCondition_44 T) :
    IocCondition (factorialInProof_71 T) :=
  iocConditionFactorial hT natDegreeCastNonneg rangeNonnegAbsOfNonneg factorialCondition_10
    hprodPrimeFactors naturalRadicalLeRange iocNaturalRadical

theorem arithmeticExplicitInequalities_41 (hT : ArithmeticCondition_44 T) : CastRingHomSeparableCondition_15 (arithmeticExplicitInequalities_13 T) :=
  arithmeticExplicitInequalities_38 hT natDegreeCastNonneg naturalRadicalPrimeFactors_2 castAbsOneLeAbs hEvalPrime

theorem computableGt_49 (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_4 T x.1 x.2.1 x.2.2) ∧
      Computable₂ (factorialInProof_60 T) ∧ Computable₂ (factorialInProof_71 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_13 T x.1 x.2.1 x.2.2) :=
  computableCondition_54 T hT

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
