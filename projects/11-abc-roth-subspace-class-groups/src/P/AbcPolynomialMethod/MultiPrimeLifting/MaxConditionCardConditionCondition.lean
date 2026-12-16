import P.AbcPolynomialMethod.MultiPrimeLifting.CardCondition
import P.AbcPolynomialMethod.MultiPrimeLifting.ExpIsUnitCondition
import P.AbcPolynomialMethod.MultiPrimeLifting.ResLog
import P.AbcPolynomialMethod.MultiPrimeLifting.ExplicitBoundsCondition
import P.AbcPolynomialMethod.MultiPrimeLifting.RootAckLamCondition

namespace ExplicitBounds

def MaxConditionCardConditionCondition_2 : Prop :=
  ExplicitBoundsCondition_21 ∧ ExplicitBoundsCondition_26 ∧ MaxCondition_37 ∧ ExplicitBoundsCondition_14 ∧ ExplicitBoundsCondition_22 ∧ ExplicitBoundsCondition_32 ∧
  CardCondition_54 ∧ PrimesCondition_5 ∧ PrimesCondition_7 ∧ PrimesCardCondition_9 ∧ PrimesCardCondition_8 ∧
  PrimesCondition_6 ∧ PrimesLogCondition_10 ∧ ExpIsUnitCondition_2 ∧ ScaleCardCondition ∧
  RootAckLamCondition

theorem maxConditionCardCondition : MaxConditionCardConditionCondition_2 :=
  ⟨absLeZpowLeZpowRight, zeroLtOneTransLe_2, maxCondition_10, absPowMulComm_2, outZeroLtOne, zpowNatCastAbsCast,
    cardCondition_34, primesCondition_3, primesCondition, biUnionMemBiUnion, cardModCast,
    primesCondition_4, filterNotLt, filterPrimes_4, hzErrPartsDep,
    castNonneg_3⟩

end ExplicitBounds
