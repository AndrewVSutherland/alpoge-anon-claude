module
public import P.SzpiroConjecture.DiscriminantVolumes.FilterHsplit
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCount
public import P.SzpiroConjecture.ConductorCounting.RangeFins
public import P.SzpiroConjecture.ConductorCounting.CastNeZeroMulIdentity
public import P.SzpiroConjecture.ConductorCounting.HuniqWeierstrassCurve
public import P.SzpiroConjecture.ConductorCounting.InlInr
public import P.SzpiroConjecture.ConductorCounting.FactorialNeZeroIcc
public import P.SzpiroConjecture.ConductorCounting.EqZeroOrPosCoprimeZeroLeft
public import P.SzpiroConjecture.ConductorCounting.SummableGtHlocal
public import P.SzpiroConjecture.ConductorCounting.HstarValuation
public import P.SzpiroConjecture.ConductorCounting.HcountLeTotal
public import P.SzpiroConjecture.ConductorCounting.HagreePrime
public import P.SzpiroConjecture.ConductorCounting.UnfoldConductor
public import P.SzpiroConjecture.ConductorCounting.PrimeCondition
public import P.SzpiroConjecture.ConductorCounting.ToZModVariableChange
public import P.SzpiroConjecture.ConductorCounting.HasCoefficientOrdersVariableChange
public import P.SzpiroConjecture.ConductorCounting.TranslatePrimeP
public import P.SzpiroConjecture.ConductorCounting.OutPrimePadicInt
public import P.SzpiroConjecture.ConductorCounting.IsMultiplicativeZetaNatCast
public import P.SzpiroConjecture.ConductorCounting.Computable
public import P.SzpiroConjecture.ConductorCounting.ZeroLtOneTransLe
public import P.SzpiroConjecture.ConductorCounting.MulDivCancelSubAddCancel
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCount2
public import P.SzpiroConjecture.ConductorCounting.LtOrGeIntervalCases
public import P.SzpiroConjecture.ConductorCounting.MulPosAddPos
public import P.SzpiroConjecture.ConductorCounting.OutPrime
public import P.SzpiroConjecture.ConductorCounting.PrimeConditionPrimeCondition
public import P.SzpiroConjecture.ConductorCounting.NeZeroPowNeZero
public import P.SzpiroConjecture.ConductorCounting.HboundOggValues
public import P.SzpiroConjecture.ConductorCounting.InnerRange
public import P.SzpiroConjecture.ConductorCounting.NatAbsDivisors
public import P.SzpiroConjecture.ConductorCounting.PrimeCondition2
public import P.SzpiroConjecture.ConductorCounting.NotOrNotNot
public import P.SzpiroConjecture.ConductorCounting.UnfoldHasCoefficientOrders
public import P.SzpiroConjecture.ConductorCounting.ZMODNcardCondition
public import P.SzpiroConjecture.ConductorCounting.PowIdentitySqrtEqRpow
public import P.SzpiroConjecture.ConductorCounting.InvertibleInvertibleOfNonzero
public import P.SzpiroConjecture.ConductorCounting.MulActionOrbitRelApply
public import P.SzpiroConjecture.ConductorCounting.FinsuppProd
public import P.SzpiroConjecture.ConductorCounting.NatAbsMulNeZero
public import P.SzpiroConjecture.ConductorCounting.FactorizationSupport
public import P.SzpiroConjecture.ConductorCounting.Hprod
public import P.SzpiroConjecture.ConductorCounting.HcountCastNonneg
public import P.SzpiroConjecture.ConductorCounting.CardConditionHm
public import P.SzpiroConjecture.ConductorCounting.PowDivisibilityEqOrNe
public import P.SzpiroConjecture.ConductorCounting.PosHstar
public import P.SzpiroConjecture.ConductorCounting.HWPowDivisibility
public import P.SzpiroConjecture.ConductorCounting.UnfoldSatisfiesStarCondition
public import P.SzpiroConjecture.ConductorCounting.KeyPrimeCondition
public import P.SzpiroConjecture.ConductorCounting.HDPowIdentity
public import P.SzpiroConjecture.ConductorCounting.FinsuppProd2
public import P.SzpiroConjecture.ConductorCounting.HtailHcard
public import P.SzpiroConjecture.ConductorCounting.TypeIAbsurd
public import P.SzpiroConjecture.ConductorCounting.PrimeKey
public import P.SzpiroConjecture.ConductorCounting.HsplitHstar
public import P.SzpiroConjecture.ConductorCounting.ValuationIffTypeI
public import P.SzpiroConjecture.ConductorCounting.HcoeffCastNonneg
public import P.SzpiroConjecture.ConductorCounting.RpowPosOfPosRpowNatCast
public import P.SzpiroConjecture.ConductorCounting.H2Prime
public import P.SzpiroConjecture.ConductorCounting.ExistsIsIntegralIntegralModel
public import P.SzpiroConjecture.ConductorCounting.VariableChangeAW
public import P.SzpiroConjecture.ConductorCounting.HprimePrime2
public import P.SzpiroConjecture.ConductorCounting.HstarIdeal
public import P.SzpiroConjecture.ConductorCounting.HcuspHstep
public import P.SzpiroConjecture.ConductorCounting.HcuspHtriple
public import P.SzpiroConjecture.ConductorCounting.HasCoefficientOrdersMono
public import P.SzpiroConjecture.ConductorCounting.HPdimTToFinset
public import P.SzpiroConjecture.ConductorCounting.PrimeCondition3
public import P.SzpiroConjecture.ConductorCounting.IccZMOD
public import P.SzpiroConjecture.ConductorCounting.HprimePrime
public import P.SzpiroConjecture.ConductorCounting.SumLeSumRange
public import P.SzpiroConjecture.ConductorCounting.SummableOfNonnegOfLe

@[expose] public section

namespace Corollaries.ConductorCount

open AbcStatement Corollaries.ConductorCountBounds

theorem hcuspHstepPrimeCondition : PrimeWeierstrassCurveCondition_8 :=
  hcuspHstep outPrimePadicInt hasCoefficientOrdersVariableChange
    (unfoldHasCoefficientOrders primeCondition_10 primeCondition_12)
    (unfoldSatisfiesStarCondition primeCondition_10) powDivisibilityEqOrNe

theorem corollariesConductorCount_16 : PrimeWeierstrassCurveCondition_9 := existsIsIntegralIntegralModel hcuspHstepPrimeCondition

theorem hcuspHtriple_2 : PrimeWeierstrassCurveCondition_13 :=
  hcuspHtriple hWInProof hWInProof_2 primePadicInt
    hWPowDivisibility

theorem hcuspHtriple_3 : PrimeWeierstrassCurveCondition_22 := hCHW hcuspHtriple_2

theorem hcuspHtripleHstarValuation : PrimeWeierstrassCurveCondition_2 :=
  hboundOggValues hcuspHtriple_3 (hstarValuation powDivisibilityEqOrNe)

theorem hprimePrimeOutPrime : ZMODCondition_2 primeHaveI :=
  hprimePrime_3 outPrime_22 hstarIdeal
    powDivisibilityEqOrNe

theorem primeCondition_18 : PrimeCondition_34 :=
  primeKey corollariesConductorCount_16
    (valuationIffTypeI typeIAbsurd h2Prime powDivisibilityEqOrNe)

theorem hagreePrimePrimeCondition : PrimeConditionConductorCondition :=
  hagreePrime primeCondition_18

theorem unfoldConductor_2 : BijOnWeierstrassCurveCondition :=
  huniqWeierstrassCurve invertibleInvertibleOfNonzero mulActionOrbitRelApply
    unfoldConductor hagreePrimePrimeCondition

theorem zMODCondition : ZMODCondition_3 := factorizationSupport ltOrGeIntervalCases

theorem coprimeCondition_3 : CoprimeCondition_6 :=
  eqZeroOrPosCoprimeZeroLeft rangeFins zMODCondition finsuppProdInProof_2

theorem hsplitHstarPrimeCondition : PrimeHasSumCondition_2 :=
  hcoeffCastNonneg
    (hsplitHstar primeCondition_9 (neZeroPowNeZero_5 innerRange)
      castNeZeroMulIdentity
      (posHstar innerRange (neZeroPowNeZero_5 innerRange)))
    rpowPosOfPosRpowNatCast

theorem hprimePrime_8 : RangeCondition_19 := hprimePrime_4 sumLeSumRange

theorem hprimePrime_5 : HasSumRangeCondition := summableOfNonnegOfLe_2 hprimePrime_8

theorem coprimeConditionHprimePrime : MultipliablePrimesCondition_2 :=
  summableGtHlocal coprimeCondition_3
    (factorialNeZeroIcc coprimeCondition_3 isMultiplicativeZetaNatCast hsplitHstarPrimeCondition
      hprimePrime_5)
    hsplitHstarPrimeCondition hprimePrime_5

theorem hprimePrime_6 : MultipliablePrimesCondition :=
  mulPosAddPos coprimeConditionHprimePrime rpowPosOfPosRpowNatCast hprimePrime_5
    volumeNeTopOfLeNeTop

theorem baseHbase : CardNcardCondition :=
  inlInr_94
    (cardConditionHm zMODNcardCondition powIdentitySqrtEqRpow iccZMOD
      hmonoHanti volumeNeTopOfLeNeTop transLeRpowPosOfPos finiteIccProd)
    volumeNeTopOfLeNeTop

theorem filterHsplitHprod (C₁ C₂ : ℕ → ℕ) (h₁ : CardCondition_20 C₁)
    (h₂ : PrimeConditionCardCondition C₂) : CardIccCondition C₁ C₂ :=
  corollariesConductorCount_12 h₁ h₂ (filterHsplit primeFactorsCard) primeFactorsCard
    finiteIccProd mulDivCancelSubAddCancel
    (natAbsDivisors
      (natAbsMulNeZero mulDivCancelSubAddCancel isMultiplicativeZetaNatCast)
      (hprodInProof mulDivCancelSubAddCancel isMultiplicativeZetaNatCast)
      finsuppProdInProof_2)
    (hcountCastNonneg baseHbase zMODCondition finsuppProdInProof_2)
    (hDPowIdentity_3 notOrNotNot
      (finsuppProdInProof mulDivCancelSubAddCancel) mulDivCancelSubAddCancel)
    corollariesConductorCount_14 keyPrimeCondition htailHcard hPdimTToFinset

theorem maxCondition_19 : MaxCondition_23 :=
  hCoeffInProof_7 maxUnfold_2 lowFilter_2
    filterHsplitHprod (filterHsplit primeFactorsCard) volumeNeTopOfLeNeTop
    coprimeConditionHprimePrime zeroLtOneTransLe primeConditionPrimeCondition

theorem maxConditionUnfoldConductor : NcardConditionMaxCondition :=
  himageImageEq maxCondition_19
    hprimePrimeOutPrime unfoldConductor_2

theorem corollariesConductorCount_18 : QualitativeNaturalAbcNcardCondition :=
  existsNatOneDivLtGcongr maxConditionUnfoldConductor

theorem hprimePrime_7 : QualitativeNaturalAbcCondition_13 :=
  corollariesConductorCount_10 corollariesConductorCount_18 hprimePrime_6
    hprimePrimeOutPrime hcountLeTotal

theorem computableCorollaries : ComputableMaxCondition_3 :=
  computableInProof_54 corollariesInProof_213

theorem existsComputableNcardCondition (hA : ComputableNaturalAbc)
    (hC : ∃ C : ℕ → ℕ, Computable C ∧ CoprimeNaturalRadicalCondition C) :
    ∃ D : ℕ → ℕ, Computable D ∧ NcardCondition_6 D := by
  obtain ⟨K, hK, hK'⟩ := hA
  obtain ⟨C, hC, hC'⟩ := hC
  exact ⟨_, computableCorollaries K C hK hC, maxConditionUnfoldConductor K C hK' hC'⟩

end Corollaries.ConductorCount
