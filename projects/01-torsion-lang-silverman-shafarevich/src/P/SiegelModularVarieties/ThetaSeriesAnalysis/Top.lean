import P.SiegelModularVarieties.ThetaSeriesAnalysis.TopGoodCutEqnData
import P.SiegelModularVarieties.UniformOptimalBounds.AckAckLeAck
import P.SiegelThetaBounds.IntegralClosureBounds.ValuationConditionAlgebraMap
import P.SiegelModularVarieties.ThetaSeriesAnalysis.CardToSubmodule
import P.SiegelModularVarieties.ThetaSeriesAnalysis.AddTransposeMul
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SchemeSettingAlg
import P.SiegelModularVarieties.ThetaSeriesAnalysis.NormMulLeOfLeNormAddLeOfLe
import P.SiegelModularVarieties.ThetaSeriesAnalysis.HasSumGeometricTwoSym
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SchemeSettingNonnegativeBound
import P.SiegelModularVarieties.ThetaSeriesAnalysis.P2Sym
import P.SiegelThetaBounds.IntegralClosureBounds.SubgroupForAllData
import P.SiegelModularVarieties.ThetaSeriesAnalysis.Gen
import P.SiegelModularVarieties.ThetaSeriesAnalysis.InrSummableExpSummable

set_option autoImplicit false
namespace SiegelOptimalBounds
open SiegelModularVarieties SiegelZilberPink

theorem coefficientNormSubgroupRel_2 : SubMembershipValuationCondition :=
  G.valuationConditionAlgebraMap (coefficientNormInProof_6 ⟨⟩) (schemeSettingCoefficientNorm ⟨⟩) (allDataSubmoduleMatrix ⟨⟩) (allDataSubmoduleMatrix_3 ⟨⟩) (idealConditionCoefficientNorm_3 ⟨⟩) (submoduleMatrixIdealCondition_10 ⟨⟩) (idealConditionDenSym_2 ⟨⟩)
    (subgroupRel ⟨⟩)

theorem sumMemSubmodule_2 : J.TopGoodCutEqnData :=
  ⟨top J.iffSchemeSetting, coefficientNormSubgroupRel_2, P.schemeSettingNonnegativeBound J.schemeSetting (E.constMono J.schemeSetting) E.nonnegativeBoundNonnegative, P.schemeSettingMemNhds, valuationSubringOver.schemeSettingP1, P.schemeSettingAlg, C.inrSummableExpSummable, cardToSubmodule,
    Q.subgroupForAllData_2, Q.cutSpanBound (mvPolynomialInProof_62 ⟨⟩) (submoduleMatrix_39 ⟨⟩) (binaryPolynomial_2 ⟨⟩) (submoduleMatrix_42 ⟨⟩) (submoduleMatrixHselfUnfold_3 ⟨⟩) (coefficientNormHselfUnfold_3 ⟨⟩)
      (subgroupRel ⟨⟩)⟩

theorem rootInProof_2 : ComputableNumberFieldCondition := J.schemeSettingTop sumMemSubmodule_2

end SiegelOptimalBounds
