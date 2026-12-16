module
public import P.SzpiroConjecture.ConductorCounting.ExistsComputableNcardCondition
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Corollaries
public import P.SzpiroConjecture.TamagawaNumbers.HnEqZeroOrPos
public import P.SzpiroConjecture.TamagawaNumbers.HstarTypeI
public import P.SzpiroConjecture.TamagawaNumbers.OneLeIffNeZeroProdNeZeroIff
public import P.SzpiroConjecture.TamagawaNumbers.UnivInl
public import P.SzpiroConjecture.TamagawaNumbers.HasStarOrdersSatisfiesStar
public import P.SzpiroConjecture.TamagawaNumbers.HTHasStarOrders
public import P.SzpiroConjecture.TamagawaNumbers.HTHasCoefficientOrders
public import P.SzpiroConjecture.TamagawaNumbers.UnivInr
public import P.SzpiroConjecture.TamagawaNumbers.NonsingularPointsAddSubgroup
public import P.SzpiroConjecture.TamagawaNumbers.ReplaceAffine
public import P.SzpiroConjecture.TamagawaNumbers.TypeIAbsurd
public import P.SzpiroConjecture.TamagawaNumbers.HnormBaseChange
public import P.SzpiroConjecture.TamagawaNumbers.PrimePadicInt
public import P.SzpiroConjecture.TamagawaNumbers.ConductorCountConductor
public import P.SzpiroConjecture.TamagawaNumbers.HclosedElimNode
public import P.SzpiroConjecture.TamagawaNumbers.HunivNonsingularPoints
public import P.SzpiroConjecture.TamagawaNumbers.HcoverInsert
public import P.SzpiroConjecture.TamagawaNumbers.HimageNonsingularPoints
public import P.SzpiroConjecture.TamagawaNumbers.FormHeightBaseChange
public import P.SzpiroConjecture.TamagawaNumbers.VariableChangeWeierstrassCurve
public import P.SzpiroConjecture.TamagawaNumbers.BaseChangeMap
public import P.SzpiroConjecture.TamagawaNumbers.HstalkNormLeOne
public import P.SzpiroConjecture.TamagawaNumbers.HcoverHsing
public import P.SzpiroConjecture.TamagawaNumbers.PadicIntNormLeOne
public import P.SzpiroConjecture.TamagawaNumbers.HsingNormedField
public import P.SzpiroConjecture.TamagawaNumbers.AlgebraMapPadicInt
public import P.SzpiroConjecture.TamagawaNumbers.IsUnitDvd
public import P.SzpiroConjecture.TamagawaNumbers.NegMemNonsingularPoints
public import P.SzpiroConjecture.TamagawaNumbers.NonsingularPointsAddZero
public import P.SzpiroConjecture.TamagawaNumbers.NormNeZeroIffOneNeZero
public import P.SzpiroConjecture.TamagawaNumbers.CastNeZeroOut
public import P.SzpiroConjecture.TamagawaNumbers.H2EvenOrOdd
public import P.SzpiroConjecture.TamagawaNumbers.PowOneDvdAdd
public import P.SzpiroConjecture.TamagawaNumbers.PrimeHsupp
public import P.SzpiroConjecture.TamagawaNumbers.TypeIITypeIII
public import P.SzpiroConjecture.TamagawaNumbers.PrimeDivisibilityPowDvdOfDvdMul
public import P.SzpiroConjecture.TamagawaNumbers.TypeIVStarTypeIIIStar
public import P.SzpiroConjecture.TamagawaNumbers.TypeIStarTypeIIStar
public import P.SzpiroConjecture.TamagawaNumbers.TypeIITypeIV
public import P.SzpiroConjecture.TamagawaNumbers.AddEvenOdd
public import P.SzpiroConjecture.TamagawaNumbers.SatisfiesStarConditionOdd
public import P.SzpiroConjecture.TamagawaNumbers.TypeIIITypeIIIStar

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount

theorem unfoldConductor_3 : WeierstrassCurveVariableChange_4 :=
  variableChangeWeierstrassCurve unfoldConductor

theorem corollariesInProof_468 : WeierstrassCurvePrimeCondition_8 := baseChangeMap_4 hcuspHstepPrimeCondition

theorem h2Prime_7 : PrimeWeierstrassCurveCondition_3 :=
  factorialInProof_158 (hstarTypeI powDivisibilityEqOrNe)
    (valuationIffTypeI typeIAbsurd h2Prime powDivisibilityEqOrNe)
    (fun _ => componentCountInProof typeIITypeIV typeIIITypeIIIStar
      typeIStarTypeIIStar (satisfiesStarConditionOdd h2EvenOrOdd)
      (h2InProof h2EvenOrOdd))
    fun _ => componentCountInProof_2 typeIITypeIII typeIVStarTypeIIIStar
      (primeDivisibilityPowDvdOfDvdMul h2EvenOrOdd)

theorem h2Prime_6 : WeierstrassCurvePrimeCondition_10 :=
  formHeightBaseChange hcuspHtripleHstarValuation corollariesInProof_468 h2Prime_7

theorem h2Prime_3 : WeierstrassCurveIsGloballyMinimal_10 :=
  (oneLeIffNeZeroProdNeZeroIff h2Prime_6).1

theorem h2Prime_2 : WeierstrassCurveIsGloballyMinimal_12 :=
  (oneLeIffNeZeroProdNeZeroIff h2Prime_6).2

theorem corollariesInProof_345 : PrimeWeierstrassCurveCondition_6 :=
  negMemNonsingularPoints (nonsingularPointsAddZero hstalkNormLeOne)

theorem corollariesInProof_505 : PrimeWeierstrassCurveCondition_5 :=
  himageNonsingularPoints addEquivOfBijective hstalkNormLeOne
    normNeZeroIffOneNeZero

theorem replaceAffine_2 : PrimeWeierstrassCurveCondition_7 := hnormBaseChange replaceAffine

theorem corollariesInProof_534 : PrimeWeierstrassCurveCondition_38 := castNeZeroOut_4 primePadicInt_2

theorem typeIAbsurdReplaceAffine : CorollariesCondition_171 :=
  corollariesInProof_221 typeIAbsurd_2
    (nonsingularPointsAddSubgroup hcoverInsert replaceAffine) univInl
    (univInr primePadicInt_2)
    (hTHasCoefficientOrders primePadicInt_2)
    (hTHasStarOrders corollariesInProof_534 (powOneDvdAdd corollariesInProof_534))
    (hasStarOrdersSatisfiesStar primePadicInt_2 corollariesInProof_534
      (powOneDvdAdd corollariesInProof_534))

theorem replaceAffine_3 : PrimeWeierstrassCurveCondition_26 :=
  typeIAbsurdReplaceAffine corollariesInProof_505 replaceAffine_2

theorem hcoverHsing_3 : CorollariesCondition_255 :=
  hnEqZeroOrPos hunivNonsingularPoints isUnitDvd fun h =>
    hcoverHsing hcoverInsert algebraMapPadicInt
      (padicIntNormLeOne primePadicInt_2)
      (hsingNormedField h algebraMapPadicInt)

theorem hcoverHsing_4 : PrimeWeierstrassCurveCondition :=
  hcoverHsing_3 corollariesInProof_505 corollariesInProof_86

theorem primeHsuppH2Prime : WeierstrassCurveIsGloballyMinimal_15 :=
  primeHsupp corollariesInProof_468 h2Prime_7 corollariesInProof_505
    replaceAffine_3 hcoverHsing_4

theorem hcoverHsing_2 : ConductorWeierstrassCurveCondition :=
  ⟨conductorCountConductor hcuspHtripleHstarValuation,
    hclosedElimNode corollariesInProof_345 hcoverHsing_4⟩

end Corollaries
