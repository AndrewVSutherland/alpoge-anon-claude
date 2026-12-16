import P.SiegelThetaBounds.MonodromyBounds.FactorialBoundPowIdentity
import P.SiegelThetaBounds.MonodromyBounds.AckMembership2
import P.SiegelThetaBounds.MonodromyBounds.UniformBounds
import P.SiegelThetaBounds.MonodromyBounds.PowerSeries
import P.SiegelThetaBounds.MonodromyBounds.SingleIdentityContainsSpecial
import P.SiegelThetaBounds.ThetaMapImages.MatrixSingleIdentity
import P.SiegelThetaBounds.MonodromyBounds.CartanMatrixIdentity
import P.SiegelThetaBounds.MonodromyBounds.ForAllDataDetIdentity
import P.SiegelThetaBounds.ThetaMapImages.SpanEqV
import P.SiegelModularVarieties.ThetaSeriesAnalysis.CoefficientNormHselfUnfold
import P.MixedShimuraVarieties.MixedCaseAssembly.MidExt

set_option autoImplicit false
namespace MixedShimuraBounds.R
open PureShimura MixedShimura PureShimuraFromComplexityBound
theorem relSubgroupRel_2 : ProofCondition_4 :=
  have rel := SiegelModularVarieties.GaloisOrbitLemmas.I.leTransAeval (subgroupRel ⟨⟩) (forAllDataStar ⟨⟩)
  have fr := PureShimuraBounds.IdealMvPolynomialCondition_6.vEqAlgebraicIndependent (subIffSubgroup_2 ⟨⟩) (subringSpanBound ⟨⟩)
  have aMemIntermediateField := MonodromyBounds.CommuteFourTheory.analyticAtFactorialBound lieCanonicalHeights.lv lieCanonicalHeights.addBound_3 lieCanonicalHeights.dimInProof_3 lieCanonicalHeights.dimInProof_2 (equivPerm_12 ⟨⟩)
    (SiegelModularVarieties.GaloisOrbitLemmas.sepResMap (allData_2 ⟨⟩) (equivPermTheo ⟨⟩) (equivPermTheo_2 ⟨⟩) (equivPermSubgroupSubalgebra ⟨⟩)) (SiegelModularVarieties.GaloisOrbitLemmas.leRflLeDivIffMap SiegelModularVarieties.GaloisOrbitLemmas.starRingEndMulConj)
    (subgroupSubalgebraSubmodule ⟨⟩) (subgroupSubalgebra_6 ⟨⟩) (PureShimuraBounds.H.G.cartanMatrixIdentity lieCanonicalHeights.ch lieCanonicalHeights.aut lieCanonicalHeights.lv lieCanonicalHeights.addBound_3 lieCanonicalHeights.dimInProof_3 lieCanonicalHeights.dimInProof_2 (subgroupSubalgebraSubringLie ⟨⟩) SiegelModularVarieties.GaloisOrbitLemmas.cardPolynomialIdentity_2)
  have lv := H.E.uniformBounds_93 lieCanonicalHeights.subringInProof_26 lieCanonicalHeights.ub (allDataDenSym ⟨⟩) (submoduleSubIff_2 ⟨⟩) (submoduleSubIff ⟨⟩) (equivPerm_12 ⟨⟩) (subgroupRel ⟨⟩) (forAllDataHcoordEach_2 ⟨⟩)
    (submoduleCoefficientNorm_2 ⟨⟩) (subIffDecayLog ⟨⟩) rel (SiegelModularVarieties.GaloisOrbitLemmas.hcoordEach.polynomialIdentityRepeat (subIff_17 ⟨⟩) (forAllDataHcoordEach_2 ⟨⟩) (forAllDataHcoordEach ⟨⟩)) (hcoordEachIdealMembership ⟨⟩)
    (subgroupSubalgebra_5 ⟨⟩) (mvPolynomialInProof_253 ⟨⟩) (spanBoundMvPolynomial ⟨⟩) (mvPolynomialHcoordEach ⟨⟩) (mvPolynomialHcoordEach_2 ⟨⟩) (hcoordEach_5 ⟨⟩) (coefficientNormAllData ⟨⟩)
    (coefficientNormInProof_8 ⟨⟩) (ncardCardIdealCondition ⟨⟩) (idealConditionCoefficientNorm ⟨⟩) aMemIntermediateField
  MixedShimura.R.C.powerSeries_8 submoduleFrameSubalgebra.wt (MixedShimura.R.C.normIffPrimeBoundMap SiegelOptimalBounds.subgroupForAllData SiegelOptimalBounds.subgroupSubmodule_2 (forAllDataStar ⟨⟩) rel (idealConditionAll ⟨⟩) (allSubgroupRel ⟨⟩) (uniformPoints_39 ⟨⟩)
      (uniformPointsSubgroupSubalgebra ⟨⟩) (allDataHcomapRange ⟨⟩) lieCanonicalHeights.addBound_3 submoduleFrameSubalgebra.wt o.aevalIff_29 (DvdNatAbsTraceTransposeTheory.hpMvPolynomial spanIdentityUniformPoints.m0 spanIdentityUniformPoints.k spanIdentityUniformPoints.addBound_52) lv)
    (H.U.addCasesSym.singleIdentityContainsSpecial submoduleFrameSubalgebra.wt submoduleFrameSubalgebra.h0 PureShimuraBounds.IdealMvPolynomialCondition_6.idealMvPowerSeries.idealLeTrans fr (uniformPointsSubgroupSubalgebra ⟨⟩) (valuationIdentityAll ⟨⟩))
    (H.U.addCasesSym.matrixSingleIdentity submoduleFrameSubalgebra.wt submoduleFrameSubalgebra.h0 PureShimuraBounds.IdealMvPolynomialCondition_6.completionIdentity PureShimuraBounds.IdealMvPolynomialCondition_6.mono PureShimuraBounds.IdealMvPolynomialCondition_6.idealMvPowerSeries.idealLeTrans fr
      (H.TowEqFalseIffTheory.EqFalseIffHqTheory.mulIdentity_221 (uniformPointsSubgroupSubalgebra ⟨⟩) (subringSpanBound ⟨⟩) (spanBoundUniformPoints ⟨⟩) (spanBoundUniformPoints_2 ⟨⟩) (spanBoundUniformPoints_3 ⟨⟩)))
theorem rBoundContainsSpecialLinear_2 {F : ℕ → ℕ} (g : PureShimuraBounds.submoduleCompletion F) {S : EvenAevalIdentityValuationData} (h : ∀ D R, PureShimuraBounds.mvPowerSeries_3 D R → PureShimuraBounds.H.subalgebraInProof S D (F R)) : SubringSubCondition_5 (PureShimuraBounds.casesZero F) S :=
  factorialBoundPowIdentity o.aevalIff_3 PureShimuraBounds.H.forAllDataDetIdentity relSubgroupRel_2 g h
end MixedShimuraBounds.R
