module
public import P.SzpiroConjecture.NewformLevels.CuspForm
public import P.SzpiroConjecture.NewformLevels.LeAntisymmSupLe
public import P.SzpiroConjecture.NewformLevels.PosOfNeZeroDvdMulRight
public import P.SzpiroConjecture.NewformLevels.PosPowTwo
public import P.SzpiroConjecture.NewformLevels.NeZeroZMod
public import P.SzpiroConjecture.NewformLevels.NeZeroHzero
public import P.SzpiroConjecture.NewformLevels.UnfoldReduceIte
public import P.SzpiroConjecture.NewformLevels.HllMulDivCancelLeft
public import P.SzpiroConjecture.NewformLevels.NeZeroHterm
public import P.SzpiroConjecture.NewformLevels.FormHeightNeZero
public import P.SzpiroConjecture.NewformLevels.HgoodDvdPowSelf
public import P.SzpiroConjecture.NewformLevels.NeZeroSubgroup
public import P.SzpiroConjecture.NewformLevels.PiNeZeroDivMulCancel
public import P.SzpiroConjecture.NewformLevels.LtOrGeNeZero
public import P.SzpiroConjecture.NewformLevels.FactorialPrimeTwo
public import P.SzpiroConjecture.NewformLevels.DenomUniqueEq
public import P.SzpiroConjecture.NewformLevels.HCPowDivisibility

@[expose] public section

namespace Corollaries

theorem hTypeInProof (hCoeffInProof_11 : WeierstrassCurvePrimeCondition) (hTypeInProof_18 : PrimeEquivCondition)
    (ihxInProof : CuspFormPrimeCondition) (hTypeInProof_15 : CorollariesCondition_32) : WeierstrassCurvePrimeCondition_2 :=
  have filterInProof_55 := posOfNeZeroDvdMulRight cuspFormInProof leAntisymmSupLe hTypeInProof_18
  have argumentInProof_33 := posPowTwo cuspFormInProof leAntisymmSupLe
  have hType := neZeroHzero neZeroZMod
  have hHType := formHeightNeZero unfoldReduceIte hllMulDivCancelLeft
    neZeroHterm hType
  factorialPrimeTwo hCoeffInProof_11 filterInProof_55 argumentInProof_33 neZeroZMod
    (hgoodDvdPowSelf hType hHType filterInProof_55 argumentInProof_33 ihxInProof cuspFormInProof
      leAntisymmSupLe)
    (ltOrGeNeZero (neZeroSubgroup hTypeInProof_15) piNeZeroDivMulCancel)

theorem hTypeInProof_2 (hCoeffInProof_11 : WeierstrassCurvePrimeCondition) (hTypeInProof_18 : PrimeEquivCondition)
    (ihxInProof : CuspFormPrimeCondition) (hTypeInProof_15 : CorollariesCondition_32) (hTypeInProof_10 : WeierstrassCurvePeriodPairCondition)
    (hCoeffInProof_10 : WeierstrassCurveIsGloballyMinimal) (hTypeInProof_11 : WeierstrassCurveCuspFormCondition) (hCoeffInProof_17 : WeierstrassCurveMaxCondition)
    (dualInProof_85 : QualitativeNaturalAbcCondition_3) (argumentInProof_23 : QualitativeNaturalAbcCondition_4) : QualitativeNaturalAbcCondition_34 := fun hCompInProof_11 hMod =>
  hCPowDivisibility hTypeInProof_10 hCoeffInProof_10 denomUniqueEq hTypeInProof_11
    (hTypeInProof hCoeffInProof_11 hTypeInProof_18 ihxInProof hTypeInProof_15) hCoeffInProof_17 (argumentInProof_23 hCompInProof_11).2.2.2
    (dualInProof_85 hCompInProof_11) (argumentInProof_23 hCompInProof_11).1 hMod

end Corollaries
