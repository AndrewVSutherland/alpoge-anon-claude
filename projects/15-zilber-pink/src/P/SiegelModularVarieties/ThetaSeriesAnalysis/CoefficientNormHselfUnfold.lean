import P.SiegelModularVarieties.EtaleCoordinates.AllData
import P.SiegelModularVarieties.AnalyticDiscs.CoefficientNormSubmoduleSym
import P.SiegelModularVarieties.ThetaValueFields.SubalgebraLeFinrank
import P.SiegelThetaBounds.ThetaNullValues.Hscalar
import P.SiegelThetaBounds.IntegralClosureBounds.SpecMatrixLog
set_option autoImplicit false
namespace SiegelOptimalBounds
open SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas SiegelZilberPink

theorem subgroupSubmodule_2 : IntegralClosureBounds.ContainsSpecialLinearCharZero_3 := IntegralClosureBounds.xMembership_22 IntegralClosureBounds.subgroupInProof_6.valuationEqOne_3 IntegralClosureBounds.subgroupInProof_6.p3Impl IntegralClosureBounds.linearCombinationLinearCombination IntegralClosureBounds.neZeroProdNeZeroIff IntegralClosureBounds.submoduleInProof_66.ext IntegralClosureBounds.ForAllDataInProof.submoduleSubgroup_3 IntegralClosureBounds.ForAllDataInProof.h6Impl
  IntegralClosureBounds.submoduleInProof_66.monicEqAlgebraMap IntegralClosureBounds.ForAllDataInProof.metricStrictBound IntegralClosureBounds.submoduleInProof_66.existsDerivation_5 (hPowIdentity_8.leTransInProof_4 IntegralClosureBounds.subgroupInProof_6.p3Impl IntegralClosureBounds.ForAllDataInProof.submoduleSubgroup)

theorem subgroupForAllData_3 : IntegralClosureBounds.ContainsSpecialLinearCharZero_7 := IntegralClosureBounds.hMap_9.polynomialIdentityRepeat_2 IntegralClosureBounds.subgroupInProof_6.valuationEqOne_3 IntegralClosureBounds.ForAllDataInProof.mvPolynomialDvdAeval IntegralClosureBounds.submoduleInProof_66.canonicalHeights_2 IntegralClosureBounds.ForAllDataInProof.submoduleSubgroup_3
theorem subgroupForAllData : IntegralClosureBounds.ContainsSpecialLinearCharZero_4 := IntegralClosureBounds.specMatrixLog IntegralClosureBounds.subgroupInProof_6.valuationEqOne_3 IntegralClosureBounds.ForAllDataInProof.mvPolynomialDvdAeval IntegralClosureBounds.ForAllDataInProof.submoduleSubgroup IntegralClosureBounds.ForAllDataInProof.h6Impl subgroupForAllData_3

theorem coefficientNormHselfUnfold_15 (colLeSpan : ContainsSpecialLinearLieCondition_2) (decayLog : ValuationConditionPolynomial) : SubringValuationConditionCondition :=
  have o : AllData := ⟨⟩
  have aMemIntermediateField := coefficientNormSubmoduleSym (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o) (allDataHselfUnfold o) (hselfUnfoldAllData o) (hselfUnfold_2 o) (hselfUnfold_3 o) (mvPolynomialAllData o) (mvPolynomialInProof_62 o) (mvPolynomialHcMin_3 o) colLeSpan
    (idealConditionIdealCondition o) (idealCondition_3 o) (allDataSubmoduleMatrix o) (idealCondition_2 o) (submoduleMatrixIdealCondition_7 o) (allDataHconnKey o) (submoduleMatrixAllData o)
    (submoduleMatrix_76 o) (submoduleMatrixIdealCondition_6 o) (hconnRangeIdealCondition o) (idealConditionSubmoduleMatrix o) (hconnRangeIdealCondition_2 o)
  have rel := I.leTransAeval (subgroupRel o) (forAllDataStar o)
  have evalEqFderiv := I.matrixSubmodule_6 (schemeSettingCoefficientNorm o) (submoduleMatrix_39 o) (allDataSubmoduleMatrix o) (idealConditionAllData o) (allDataDenSym o) (denSymSubmoduleMatrix o) (submoduleMatrixHcoordEach o) (submoduleMatrixIdealCondition_8 o)
    (subgroupRel o) (submoduleCoefficientNorm_2 o) (coefficientNormIdealCondition_2 o) (coefficientNormIdealCondition o) (powerSeriesCoefficientNorm_3 o) rel
    (hcoordEach.polynomialIdentityRepeat (subIff_17 o) (forAllDataHcoordEach_2 o) (forAllDataHcoordEach o)) (hcoordEachIdealMembership o)
  have lv := intCardMap aMemIntermediateField evalEqFderiv (R.aIdentityDecayLog (schemeSettingCoefficientNorm o) (subgroupRel o) (forAllDataHcoordEach_2 o) (subIffSubgroup o) decayLog) (idealCondition_14 o) (idealConditionSubmoduleMatrix_3 o)
    (idealConditionHcoordEach_3 o) (hcoordEach_5 o) (coefficientNormAllData o) (coefficientNormInProof_8 o) (coefficientNormIdealCondition_3 o) (idealConditionMvPolynomial o) (idealConditionMvPolynomial_2 o)
    (idealConditionNcardCard o) (ncardCardIdealCondition o) (idealConditionCoefficientNorm o) (submoduleMatrixCoefficientNorm_9 o) (idealConditionCoefficientNorm_7 o) (idealConditionCanonicalHeights o) (allDataSubmoduleMatrix o)
    (idealConditionAllData o) (submoduleMatrixAllData o)
  have cls := CardBallCondition.normIffPrimeBoundMap subgroupForAllData subgroupSubmodule_2 (forAllDataStar o) (I.existsCharZeroIsAlgClosed_5 rel) lv (R.powBoundPolynomialIdentity (idealCondition_11 o))
    (OfAssociativeAlgebraOfAssociativeTheory.subalgebraLeFinrank (coefficientNormIdealCondition_4 o) (allDataHcomapRange o) (coefficientNormInProof_14 o)) (idealConditionAll_2 o) (idealConditionAll o) (allSubgroupRel o) (allAdjoinMembership o)
    CardBallCondition.leTransMulIdentity
  hscalarInProof_5 hPowIdentity_8.existsFactorial (forAllData_3 o) (CardBallCondition.powerSeries_8 cls (coefficientNormIdealCondition_6 o) (idealConditionValuationIdentity o) (valuationIdentityAll o) (allHscalar o)
    (hscalarAllHscalar o) (powerSeries_15 o) (hselfUnfold_2 o) (idealCondition_11 o)) (hscalarInProof_3 o) (mvPolynomialAllData o)
end SiegelOptimalBounds
