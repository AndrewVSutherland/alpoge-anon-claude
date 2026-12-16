import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariants4
import P.SerreUniformityBounds.WeilRepresentationForms.ResidueFieldValuationSubring
import P.SerreUniformityBounds.WeilRepresentationForms.MulApply
import P.SerreUniformityBounds.WeilRepresentationForms.Corollaries
import P.SerreUniformityBounds.WeilRepresentationForms.RangeIdentityCoeffIff
import P.SerreUniformityBounds.WeilRepresentationForms.AbcAndLogarithmicRadicalBound2
import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariants2
import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariants
import P.SerreUniformityBounds.WeilRepresentationForms.ModularGroupExistsSmulMemFd
import P.SerreUniformityBounds.WeilRepresentationForms.ResidualByPow
import P.SerreUniformityBounds.WeilRepresentationForms.CardIdentityCard
import P.SerreUniformityBounds.WeilRepresentationForms.HspanBDistinctHcardFilter
import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariants5
import P.SerreUniformityBounds.WeilRepresentationForms.PrimeCastNeZero
import P.SerreUniformityBounds.WeilRepresentationForms.ZModAbsOfPos
import P.SerreUniformityBounds.WeilRepresentationForms.ZModToFun
import P.SerreUniformityBounds.WeilRepresentationForms.Corollaries2
import P.SerreUniformityBounds.WeilRepresentationForms.HzeroLog
import P.SerreUniformityBounds.ModularFormValueBounds.OutPrimeHunitConj
import P.SerreUniformityBounds.JInvariantValuations.HlocalHbasis
import P.SerreUniformityBounds.JInvariantValuations.InlHdiscHunit
import P.SerreUniformityBounds.WeilRepresentationForms.Discr
import P.SerreUniformityBounds.WeilRepresentationForms.MatrixZMod

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries

theorem zModMapOne (circleMapInProof_5 : AbsoluteValueWeierstrassCurve) (iSupConstZero_2 : NumberFieldWeierstrassCurveCondition_6) (hx'UInProof : FInProof_2)
    (stdAddCharInProof_12 : WeierstrassCurvePeriodPairCondition_2) (argumentInProof_40 : WeierstrassCurveVariableChange) :
    NumberFieldWeierstrassCurveCondition_7 ∧ RelativeInequalityAtNumberField_2 ∧ RelativeInequalityAtNumberField :=
  arithmeticVariants_25 zMod_82 mapOne corollariesInProof_68 rangeIdentityCoeffIff
    hcoefInlInr arithmeticVariants_7 arithmeticVariants_8 modularGroupExistsSmulMemFd evenZMod
    cardIdentityCard_2 hspanBDistinctHcardFilter arithmeticVariants_29 primeCastNeZero zModAbsOfPos
    zModToFun_2 corollariesInProof_173 hzeroLog outPrimeHunitConj
    hlocalHbasis inlHdiscHunit discrInProof_2 circleMapInProof_5 iSupConstZero_2 hx'UInProof stdAddCharInProof_12 argumentInProof_40

theorem arithmeticVariants_37 (circleMapInProof_5 : AbsoluteValueWeierstrassCurve) (iSupConstZero_2 : NumberFieldWeierstrassCurveCondition_6) (hx'UInProof : FInProof_2)
    (stdAddCharInProof_12 : WeierstrassCurvePeriodPairCondition_2) (argumentInProof_40 : WeierstrassCurveVariableChange) : NumberFieldWeierstrassCurveCondition_7 :=
  (zModMapOne circleMapInProof_5 iSupConstZero_2 hx'UInProof stdAddCharInProof_12 argumentInProof_40).1

theorem arithmeticVariants_32 (circleMapInProof_5 : AbsoluteValueWeierstrassCurve) (iSupConstZero_2 : NumberFieldWeierstrassCurveCondition_6) (hx'UInProof : FInProof_2)
    (stdAddCharInProof_12 : WeierstrassCurvePeriodPairCondition_2) (argumentInProof_40 : WeierstrassCurveVariableChange) : RelativeInequalityAtNumberField_2 :=
  (zModMapOne circleMapInProof_5 iSupConstZero_2 hx'UInProof stdAddCharInProof_12 argumentInProof_40).2.1

theorem arithmeticVariants_31 (circleMapInProof_5 : AbsoluteValueWeierstrassCurve) (iSupConstZero_2 : NumberFieldWeierstrassCurveCondition_6) (hx'UInProof : FInProof_2)
    (stdAddCharInProof_12 : WeierstrassCurvePeriodPairCondition_2) (argumentInProof_40 : WeierstrassCurveVariableChange) : RelativeInequalityAtNumberField :=
  (zModMapOne circleMapInProof_5 iSupConstZero_2 hx'UInProof stdAddCharInProof_12 argumentInProof_40).2.2

theorem arithmeticVariants_20 (hx'UInProof : FInProof_2) : PrimeWeierstrassCurveCondition_27 :=
  primeWeierstrassCurve hx'UInProof

end Arithmetic.Variants.ModularFormHeights
