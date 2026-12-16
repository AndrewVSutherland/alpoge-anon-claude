module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.NaturalRadicalUniqueFactorization
public import P.ExplicitAbcCorollaries.IntegerCorollaries.NaturalRadicalPrimeFactorsPow
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HfullNaturalRadical
public import P.ExplicitAbcCorollaries.PrimrecConstants.NaturalRadicalPrimeFactors
public import P.ExplicitAbcCorollaries.IntegerCorollaries.MulLeMulOfNonnegRight
public import P.ExplicitAbcCorollaries.IntegerCorollaries.LeOrGt
public import P.ExplicitAbcCorollaries.PrimrecConstants.EvalAddEvalSub
public import P.ExplicitAbcCorollaries.PrimrecConstants.NatAbsNatAbsPos
public import P.ExplicitAbcCorollaries.IntegerCorollaries.FibCondition
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeCondition
public import P.ExplicitAbcCorollaries.PrimrecConstants.FilterEventuallyAtTop
public import P.ExplicitAbcCorollaries.IntegerCorollaries.GcdGcdPosOfNeZeroLeft
public import P.ExplicitAbcCorollaries.IntegerCorollaries.MulNeZeroPowNeZero
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HfullMulNeZeroIff
public import P.ExplicitAbcCorollaries.IntegerCorollaries.OnePosMulPos
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HprimFactorialIdentity
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HprimKey
public import P.ExplicitAbcCorollaries.PrimrecConstants.HfullLeSelfPow
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HfullOnePos
public import P.ExplicitAbcCorollaries.IntegerCorollaries.GcdPowNeZero
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HprimFactorialNeZero
public import P.ExplicitAbcCorollaries.IntegerCorollaries.FibFibPos
public import P.ExplicitAbcCorollaries.IntegerCorollaries.AddBoundZify
public import P.ExplicitAbcCorollaries.IntegerCorollaries.Corollaries2
public import P.ExplicitAbcCorollaries.IntegerCorollaries.GcdGcdPosOfPosLeft
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HprimNaturalRadical
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PosOfMulPosLeftNaturalRadical
public import P.ExplicitAbcCorollaries.IntegerCorollaries.Corollaries
public import P.ExplicitAbcCorollaries.IntegerCorollaries.MinLtMin
public import P.ExplicitAbcCorollaries.IntegerCorollaries.ExistsNatGeFiniteIic
public import P.ExplicitAbcCorollaries.IntegerCorollaries.MaxLeMaxRight
public import P.ExplicitAbcCorollaries.IntegerCorollaries.FiniteIccProd
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HclosureOneNeZero
public import P.ExplicitAbcCorollaries.IntegerCorollaries.ExistsNatGtMax
public import P.ExplicitAbcCorollaries.IntegerCorollaries.LtTrichotomyElim
public import P.ExplicitAbcCorollaries.PrimrecConstants.EventuallyAtTopFloorSemiring
public import P.ExplicitAbcCorollaries.PrimrecConstants.HboundNatDegree
public import P.ExplicitAbcCorollaries.PrimrecConstants.HboundLeCeil
public import P.ExplicitAbcCorollaries.PrimrecConstants.HexactHcount
public import P.ExplicitAbcCorollaries.IntegerCorollaries.FiniteIicSubset
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HbAbsPos
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HfullHbound
public import P.ExplicitAbcCorollaries.PrimrecConstants.HfullEventuallyAtTop
public import P.ExplicitAbcCorollaries.IntegerCorollaries.KPosRpowPosOfPos
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HfullFiniteIic
public import P.ExplicitAbcCorollaries.PrimrecConstants.HfullToFinset
public import P.ExplicitAbcCorollaries.IntegerCorollaries.FiniteIicProd
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PowUnboundedOfOneLtTransLe
public import P.ExplicitAbcCorollaries.IntegerCorollaries.DivAddModModLt
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HboundMax
public import P.ExplicitAbcCorollaries.IntegerCorollaries.LogMax
public import P.ExplicitAbcCorollaries.PrimrecConstants.LtMinOnePos
public import P.ExplicitAbcCorollaries.IntegerCorollaries.Corollaries3

@[expose] public section

namespace Corollaries

theorem corollariesInProof_507 : QualitativeNaturalAbcCondition_12 :=
  corollariesInProof_335 naturalRadicalPrimeFactorsPow gcdGcdPosOfNeZeroLeft_2 mulNeZeroPowNeZero minLtMin_6

theorem corollariesInProof_444 : QualitativeNaturalAbcCondition_26 :=
  corollariesInProof_206 naturalRadicalPrimeFactorsPow gcdGcdPosOfNeZeroLeft_2 mulNeZeroPowNeZero existsNatGeFiniteIic

theorem corollariesInProof_494 : QualitativeNaturalAbcCondition_23 :=
  corollariesInProof_293 naturalRadicalPrimeFactorsPow gcdGcdPosOfNeZeroLeft_2 mulNeZeroPowNeZero
    maxLeMaxRight_5

theorem hTriple_6 : QualitativeNaturalAbcGcdCondition_2 :=
  hTriple_3 naturalRadicalPrimeFactorsPow hfullNaturalRadical leOrGt gcdGcdPosOfNeZeroLeft_2
    hfullMulNeZeroIff finiteIccProd_2

theorem hTriple_5 : QualitativeNaturalAbcGcdCondition_3 :=
  hTriple_4 naturalRadicalPrimeFactorsPow hfullNaturalRadical leOrGt gcdGcdPosOfNeZeroLeft_2
    hfullMulNeZeroIff finiteIccProd_2 hclosureOneNeZero

theorem hTriple_7 : QualitativeNaturalAbcGcdCondition :=
  hTriple_2 naturalRadicalPrimeFactorsPow hfullNaturalRadical gcdGcdPosOfNeZeroLeft_2
    hfullMulNeZeroIff existsNatGtMax_2

theorem impInProof_23 : QualitativeNaturalAbcCondition_19 :=
  impInProof_14 naturalRadicalPrimeFactorsPow onePosMulPos_2 ltTrichotomyElim

theorem hprimKey_2 : QualitativeNaturalAbcCondition_15 :=
  existsImpImp_2 naturalRadicalPrimeFactorsPow naturalRadicalPrimeFactors evalAddEvalSub natAbsNatAbsPos
    gcdGcdPosOfNeZeroLeft_2 hprimKey hboundNatDegree

theorem corollariesInProof_400 : QualitativeNaturalAbcFactorial :=
  onePosImp_2 naturalRadicalPrimeFactorsPow naturalRadicalPrimeFactors hprimFactorialIdentity
    eventuallyAtTopFloorSemiring

theorem hexactHcount_3 : QualitativeNaturalAbcCondition_10 :=
  impInProof_19 naturalRadicalPrimeFactorsPow hfullNaturalRadical mulLeMulOfNonnegRight_4 primeCondition_7
    hfullLeSelfPow hboundLeCeil hexactHcount

theorem impInProof_25 : QualitativeNaturalAbcCondition_11 :=
  impInProof_17 naturalRadicalPrimeFactorsPow hfullNaturalRadical hfullOnePos
    finiteIicSubset

theorem corollariesInProof_425 : QualitativeNaturalAbcCondition_28 :=
  existsImpImp naturalRadicalPrimeFactorsPow gcdGcdPosOfNeZeroLeft_2 gcdPowNeZero
    hbAbsPos

theorem hfullHbound_2 : QualitativeNaturalAbcCondition_8 :=
  corollariesInProof_198 naturalRadicalPrimeFactorsPow hfullNaturalRadical gcdGcdPosOfNeZeroLeft_2
    gcdPowNeZero hbAbsPos hfullHbound

theorem corollariesInProof_434 : QualitativeNaturalAbcCondition_5 :=
  existsImpImp_4 naturalRadicalPrimeFactorsPow hfullNaturalRadical naturalRadicalPrimeFactors
    gcdGcdPosOfNeZeroLeft_2 hprimFactorialNeZero hfullEventuallyAtTop

theorem fibCondition_6 : QualitativeNaturalAbcCondition_30 :=
  existsImpImp_3 naturalRadicalPrimeFactorsPow fibCondition gcdGcdPosOfNeZeroLeft_2
    fibFibPos kPosRpowPosOfPos

theorem fibCondition_7 : QualitativeNaturalAbcCondition_25 :=
  corollariesInProof_203 naturalRadicalPrimeFactorsPow hfullNaturalRadical fibCondition
    gcdGcdPosOfNeZeroLeft_2 fibFibPos kPosRpowPosOfPos
    hfullFiniteIic

theorem fibCondition_5 : QualitativeNaturalAbcCondition_22 :=
  corollariesInProof_340 naturalRadicalPrimeFactorsPow hfullNaturalRadical fibCondition
    gcdGcdPosOfNeZeroLeft_2 fibFibPos kPosRpowPosOfPos
    hfullToFinset

theorem impInProof_24 : QualitativeNaturalAbcRangeCondition :=
  impInProof_12 naturalRadicalPrimeFactorsPow addBoundZify finiteIicProd

theorem corollariesInProof_455 : QualitativeNaturalAbcCondition_32 :=
  corollariesInProof_294 naturalRadicalPrimeFactorsPow mulLeMulOfNonnegRight_4 gcdGcdPosOfNeZeroLeft_2
    corollariesInProof_195 powUnboundedOfOneLtTransLe

theorem corollariesInProof_430 : QualitativeNaturalAbcCondition_29 :=
  corollariesInProof_245 naturalRadicalPrimeFactorsPow mulLeMulOfNonnegRight_4 gcdGcdPosOfNeZeroLeft_2
    corollariesInProof_195 powUnboundedOfOneLtTransLe divAddModModLt_2

theorem impHboundMax : QualitativeNaturalAbcCondition_27 :=
  impInProof_20 naturalRadicalPrimeFactorsPow gcdGcdPosOfPosLeft hboundMax

theorem logMax_12 : QualitativeNaturalAbcCondition_20 :=
  onePosElim naturalRadicalPrimeFactors hprimNaturalRadical logMax_7

theorem corollariesInProof_531 : QualitativeNaturalAbcPrimeCondition :=
  corollariesInProof_311 naturalRadicalPrimeFactorsPow filterEventuallyAtTop gcdGcdPosOfNeZeroLeft_2
    gcdPowNeZero hbAbsPos ltMinOnePos

theorem corollariesInProof_391 : QualitativeNaturalAbcCondition_2 :=
  corollariesInProof_263 naturalRadicalUniqueFactorization corollariesInProof_284

open AbcStatement

variable {ε K : ℝ}

theorem corollariesInProof_432 (hε : 0 < ε) (h : NaturalInequalityAt ε K) : MaxGcdCondition ε K :=
  gcdGcdPosOfNeZeroLeft_2 naturalRadicalPrimeFactorsPow ε K hε h

theorem maxCondition_18 (hε : 0 < ε) (h : NaturalInequalityAt ε K) : MaxCondition_33 ε K :=
  mulNeZeroPowNeZero naturalRadicalPrimeFactorsPow ε K hε (corollariesInProof_432 hε h)

theorem corollariesInProof_174 (hε : 0 < ε) (h : NaturalInequalityAt ε K) : GcdNatAbsCondition ε K :=
  hfullMulNeZeroIff naturalRadicalPrimeFactorsPow hfullNaturalRadical ε K hε (corollariesInProof_432 hε h)

theorem corollariesInProof_423 (h : NaturalInequalityAt (1 / 2) K) : NaturalRadicalCondition_6 K :=
  onePosMulPos_2 naturalRadicalPrimeFactorsPow K h

theorem factorialCondition_13 (hε : 0 < ε) (h : NaturalInequalityAt ε K) : FactorialCondition_15 ε K :=
  hprimFactorialIdentity naturalRadicalPrimeFactorsPow naturalRadicalPrimeFactors ε K hε h

theorem factorialCondition_3 (hε : 0 < ε) (h : NaturalInequalityAt ε K) :
    FactorialCondition_5 ε K :=
  hprimKey naturalRadicalPrimeFactorsPow naturalRadicalPrimeFactors ε K hε
    (corollariesInProof_432 hε h)

theorem corollariesInProof_282 (hε : 0 < ε) (hK : 1 ≤ K) (h : NaturalInequalityAt ε K) :
    CorollariesCondition_45 ε K :=
  hfullLeSelfPow naturalRadicalPrimeFactorsPow hfullNaturalRadical ε K hε hK h

theorem corollariesInProof_491 (h : NaturalInequalityAt (1 / 6) K) : PrimeConditionCondition_26 K :=
  hfullOnePos naturalRadicalPrimeFactorsPow hfullNaturalRadical K h

theorem corollariesInProof_140 (hε : 0 < ε) (h : NaturalInequalityAt ε K) : CorollariesCondition_47 ε K :=
  gcdPowNeZero naturalRadicalPrimeFactorsPow ε K hε (corollariesInProof_432 hε h)

theorem factorialCondition_6 (hε : 0 < ε) (h : NaturalInequalityAt ε K) : FactorialCondition_3 ε K :=
  hprimFactorialNeZero naturalRadicalPrimeFactorsPow naturalRadicalPrimeFactors ε K hε (corollariesInProof_432 hε h)

theorem fibCondition_4 (hε : 0 < ε) (h : NaturalInequalityAt ε K) : FibNaturalRadicalCondition ε K :=
  fibFibPos naturalRadicalPrimeFactorsPow fibCondition ε K hε (corollariesInProof_432 hε h)

theorem rangeCondition_7 (h : NaturalInequalityAt (1 / 17) K) : RangeCondition_16 K :=
  addBoundZify naturalRadicalPrimeFactorsPow K h

theorem coprimeCondition_2 (hε : 0 < ε) (hK : 1 ≤ K) (h : NaturalInequalityAt ε K) : CoprimeCondition_4 ε K :=
  corollariesInProof_195 naturalRadicalPrimeFactorsPow ε K hε hK (corollariesInProof_432 hε h)

theorem corollariesInProof_447 (hε : 0 < ε) (h : NaturalInequalityAt ε K) : NaturalRadicalCondition_8 ε K :=
  gcdGcdPosOfPosLeft naturalRadicalPrimeFactorsPow ε K hε h

theorem arithmeticCondition_157 (hε : 0 < ε) (h : NaturalInequalityAt ε K) : ArithmeticCondition_275 ε K :=
  hprimNaturalRadical naturalRadicalPrimeFactors ε K hε h

theorem corollariesInProof_384 (hε : 0 < ε) (h : NaturalInequalityAt ε K) : CoprimePrimeCondition ε K :=
  posOfMulPosLeftNaturalRadical naturalRadicalPrimeFactorsPow ε K hε h

theorem powStrictBound_57 (hK : 1 ≤ K) (h : NaturalInequalityAt (1 / 4) K) {k : ℕ}
    (hKBound : K ^ 4 * 12 ^ 5 < (1024 / 729) ^ k) (q : ℤ) :
    ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q| := by
  refine powStrictBound_18 (by linarith)
    (coprimeCondition_2 (by norm_num) hK h) (Nat.one_le_iff_ne_zero.2 ?_) hKBound q
  rintro rfl
  linarith [one_le_pow₀ (n := 4) hK, (pow_zero ((1024 : ℝ) / 729)) ▸ hKBound]

end Corollaries
