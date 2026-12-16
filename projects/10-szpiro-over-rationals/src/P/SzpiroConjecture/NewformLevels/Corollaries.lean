module
public import P.SzpiroConjecture.NewformLevels.Corollaries2
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition2
public import P.SzpiroConjecture.NewformLevels.NaturalInequalityAtMaxFactorial
public import P.SzpiroConjecture.NewformLevels.HCoeffHcent
public import P.SzpiroConjecture.NewformLevels.CastNonneg
public import P.SzpiroConjecture.NewformLevels.FactorialMulLeMulLeft
public import P.SzpiroConjecture.NewformLevels.Computable
public import P.SzpiroConjecture.NewformLevels.HCoeffHbound
public import P.SzpiroConjecture.NewformLevels.AddPosPowDivisibility
public import P.SzpiroConjecture.NewformLevels.CastNonnegOneDivLeOneDivOfLe
public import P.SzpiroConjecture.NewformLevels.HcoeffCore
public import P.SzpiroConjecture.NewformLevels.ComputableFactorialComputable
public import P.SzpiroConjecture.NewformLevels.HCoeffBaseChange
public import P.SzpiroConjecture.NewformLevels.FactorialCondition
public import P.SzpiroConjecture.NewformLevels.OneDivPosLog
public import P.SzpiroConjecture.NewformLevels.CastNonnegLtOrEq
public import P.SzpiroConjecture.NewformLevels.HcondHrange
public import P.SzpiroConjecture.NewformLevels.UnfoldAbsNonneg
public import P.SzpiroConjecture.ManinConstantBounds.PowerSeriesCoeff
public import P.SzpiroConjecture.NewformLevels.CastNonnegLeDivIff
public import P.SzpiroConjecture.ManinConstantBounds.HconstLattice
public import P.SzpiroConjecture.NewformLevels.MatrixHCoeff
public import P.SzpiroConjecture.NewformLevels.HmainLatticeIdentity
public import P.SzpiroConjecture.ModularParametrization.MaxMaxEqLeft
public import P.SzpiroConjecture.ModularParametrization.LogCondition
public import P.SzpiroConjecture.ManinConstantBounds.HwHinv
public import P.SzpiroConjecture.NewformLevels.HderivLift
public import P.SzpiroConjecture.NewformLevels.DivDiv
public import P.SzpiroConjecture.CanonicalHeightBounds.ToAffinePoint
public import P.SzpiroConjecture.NewformLevels.ExpFactorial
public import P.SzpiroConjecture.NewformLevels.OneDivPosHdisc
public import P.SzpiroConjecture.NewformLevels.HCoeffUnfold
public import P.SzpiroConjecture.NewformLevels.ComputableComputable
public import P.SzpiroConjecture.LSeriesBounds.HboundWBound
public import P.SzpiroConjecture.NewformLevels.PrimeFactorsWeierstrassCurve
public import P.SzpiroConjecture.NewformLevels.LogLogPos
public import P.SzpiroConjecture.ManinConstantBounds.CastNonnegPosOfDvdOfPos
public import P.SzpiroConjecture.NewformLevels.CastNonnegDivLeOne
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition
public import P.SzpiroConjecture.LSeriesBounds.HCoeffIcoIci
public import P.SzpiroConjecture.NewformLevels.HType

@[expose] public section

namespace Corollaries

open AbcStatement

theorem factorialInProof_173 : CuspFormCondition_3 factorialInProof_74 :=
  factorialInProof_148 factorialCondition_11 castNonnegDivLeOne
    divDiv icoIci
    (ofComplexInProof_4 icoIci injOnOfComplex)
    (errImp baseHbase (hCdefHterm injOnOfComplex))

theorem logInProof_109 : WeierstrassCurvePeriodPairCondition_7 logInProof_42 :=
  logInProof_116 powerSeriesCoeff_3 logCondition_9 maxMaxEqLeft
    hwHinv castNonnegPosOfDvdOfPos hconstLattice expExpPos
    hcardCard_4 isCompactClosedBallMetric countableCountableIUnion countableCondition_5
    cardCondition_23 meromorphicAddIdentity wIdentity_26 neZeroSummable corollariesPrime_3

theorem logFactorial_8 : WeierstrassCurvePeriodPairCondition_20 logFactorial_3 :=
  logFactorial_7 hCoeffBaseChange logInProof_109 factorialInProof_173
    baseChangeLFunction corollariesCorollariesPrime icoIci_2 corollariesInProof_81

theorem hcoeffCoreLog (hLogLeZ : NaturalInequalityAtCondition_3) : NaturalInequalityAtCondition_13 :=
  hCoeffInProof hcoeffCore logInProof_109
    factorialInProof_173 hLogLeZ baseChangeLFunction corollariesCorollariesPrime corollariesPrime
    icoIci_2 corollariesInProof_81

theorem castNonnegExpFactorial : CuspFormIteratedDerivCondition_3 factorialMaxFactorial :=
  subringMembership_44 unfoldAbsNonneg castNonneg_2 expFactorial_3
    castNonnegLeDivIff castNonnegOneDivLeOneDivOfLe factorialMulLeMulLeft
    factorialCondition_11 factorialInProof_173 neZeroDifferentiable icoIci
    (ofComplexInProof_4 icoIci injOnOfComplex) injOnOfComplex

theorem hcontContinuous_7 : WeierstrassCurvePeriodPairCondition_13 corollariesInProof_109 :=
  hCoeffInProof_5 hCoeffHbound castNonnegExpFactorial baseChangeLFunction
    corollariesCorollariesPrime hcontContinuous_2 corollariesInProof_34

theorem hboundWBoundLog (hdescInProof_3 : NaturalInequalityAtCondition_4) (argumentInProof_11 : CorollariesCondition_40)
    (stdAddCharInProof_10 : MaxFactorialCondition) : NaturalInequalityAtMaxCondition :=
  hCoeffInProof_6 hboundWBound oneDivPosHdisc hCoeffHcent
    matrixHCoeff oneDivPosLog logLogPos_6
    castNonnegExpFactorial logInProof_109 hdescInProof_3 argumentInProof_11 stdAddCharInProof_10 gcdGcdPosOfNeZeroLeft
    subNeZeroOneLeIffNeZero cRelationKey powIdentityAddIdentity.1 powIdentityAddIdentity.2.2.1
    sumIdentity_160
    baseChangeLFunction corollariesCorollariesPrime corollariesPrime_2 corollariesPrime
    corollariesInProof_152 hcontContinuous_2

theorem hboundWBoundLog_2 (hdescInProof_3 : NaturalInequalityAtCondition_4) (argumentInProof_11 : CorollariesCondition_40)
    (stdAddCharInProof_10 : MaxFactorialCondition) : NaturalInequalityAtCondition_16 :=
  hCoeffInProof_3 hboundWBound oneDivPosHdisc
    hCoeffUnfold castNonnegLtOrEq logLogPos_6
    castNonnegExpFactorial logInProof_109 hdescInProof_3 argumentInProof_11 stdAddCharInProof_10 gcdGcdPosOfNeZeroLeft
    subNeZeroOneLeIffNeZero cRelationKey powIdentityAddIdentity.1 powIdentityAddIdentity.2.2.1
    sumIdentity_160 baseChangeLFunction corollariesCorollariesPrime corollariesPrime_2
    corollariesPrime corollariesInProof_152

theorem hTypeInProof_6 (hLogLeZ : NaturalInequalityAtCondition_3) (hdescInProof_3 : NaturalInequalityAtCondition_4)
    (argumentInProof_11 : CorollariesCondition_40) (stdAddCharInProof_10 : MaxFactorialCondition) : NaturalInequalityAtCondition_20 :=
  corollariesInProof_288 addPosPowDivisibility (hcoeffCoreLog hLogLeZ)
    (hboundWBoundLog hdescInProof_3 argumentInProof_11 stdAddCharInProof_10) cRelationLinearCombination baseChangeLFunction
    denomUniqueEq corollariesPrime
    (hTypeInProof corollariesPrime_2 neZeroPowNeZero_4
      (neZeroModularForm matrixDetFinTwo_2) keySlashAction)

theorem computableCondition_103 :
    ComputableFactorialCondition_4 ∧ ComputableCondition_63 ∧ ComputableMaxCondition_2 :=
  ⟨computableFactorialComputable, computableInProof_15, computableComputable_2⟩

theorem hTypeInProof_5 (hquotInProof_2 : NaturalInequalityAtWeierstrass_2) : AbcStatementNaturalInequalityAt_2 :=
  hmainLatticeIdentity hquotInProof_2 denomUniqueEq
    (hTypeInProof corollariesPrime_2 neZeroPowNeZero_4
      (neZeroModularForm matrixDetFinTwo_2) keySlashAction)
    neZeroDifferentiable baseChangeLFunction

theorem hcondHrange_2 (discrInProof_4 : RelativeInequalityAtNumberField_3) : AbcStatementNaturalInequalityAt := hcondHrange discrInProof_4

theorem hcontContinuousHType (hCompInProof_12 : CuspFormIteratedDerivCondition) (computableCondition_148 : CuspFormExpCondition) (subringMembership_2 : DifferentiableExpCondition_6)
    (modelCondition_11 : NaturalInequalityAtWeierstrass) : AbcStatementNaturalInequalityAt_3 :=
  hderivLift_2 hCompInProof_12 computableCondition_148 subringMembership_2 modelCondition_11 hcontContinuous_2 corollariesInProof_34
    denomUniqueEq
    (hTypeInProof corollariesPrime_2 neZeroPowNeZero_4
      (neZeroModularForm matrixDetFinTwo_2) keySlashAction)
    neZeroDifferentiable baseChangeLFunction corollariesCorollariesPrime

theorem corollariesInProof_380 : PrimeConditionIsOfFinAddOrder_4 := toAffinePoint_34 powIdentityAddIdentity.1

theorem corollariesInProof_450 : AbcStatementNaturalInequalityAt_4 :=
  hKInProof gcdGcdPosOfNeZeroLeft subNeZeroOneLeIffNeZero cRelationKey
    onePosFindGreatest

theorem corollariesInProof_530 (argumentInProof_11 : CorollariesCondition_40) (stdAddCharInProof_10 : MaxFactorialCondition) :
    NaturalInequalityAtMaxFactorial :=
  corollariesInProof_279 corollariesInProof_380 argumentInProof_11 stdAddCharInProof_10 gcdGcdPosOfNeZeroLeft
    subNeZeroOneLeIffNeZero

theorem corollariesInProof_490 (argumentInProof_23 : NaturalInequalityAtPrimeCondition) (argumentInProof_11 : CorollariesCondition_40) (stdAddCharInProof_10 : MaxFactorialCondition) :
    NaturalInequalityAtWeierstrass_7 :=
  hmOneDivLtOneDivOfLt argumentInProof_23 argumentInProof_11 stdAddCharInProof_10 gcdGcdPosOfNeZeroLeft subNeZeroOneLeIffNeZero

end Corollaries
