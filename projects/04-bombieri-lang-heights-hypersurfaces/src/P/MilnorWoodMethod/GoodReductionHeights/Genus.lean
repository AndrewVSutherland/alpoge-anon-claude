import P.MilnorWoodMethod.GoodReductionHeights.SubmoduleChart
import P.MilnorWoodMethod.GoodReductionHeights.EvaluationPointCount
import P.MilnorWoodMethod.TowerVolumeBounds.Filter
import P.MilnorWoodMethod.RotationNumberBounds.FactorialConditionMonicCondition
import P.PointedCurveHeights.PointedCurveNormalForms.HnormPull
import P.MilnorWoodMethod.GoodReductionHeights.UnivImage
import P.MilnorWoodMethod.GoodReductionHeights.AppendAppendLeft
import P.MilnorWoodMethod.GoodReductionHeights.SubsetAdjoinDivNeZero
import P.MilnorWoodMethod.GoodReductionHeights.ValuationValuationLeOneIff
import P.MilnorWoodMethod.GoodReductionHeights.HlCommon
import P.MilnorWoodMethod.GoodReductionHeights.PrincipalBGt
import P.MilnorWoodMethod.GoodReductionHeights.CoverExp
import P.MilnorWoodMethod.GoodReductionHeights.ArithmeticCone
import P.MilnorWoodMethod.GoodReductionHeights.ConsCGt
import P.MilnorWoodMethod.GoodReductionHeights.LevelHzero
import P.MilnorWoodMethod.GoodReductionHeights.IsomorphicDifferentiableOn
import P.MilnorWoodMethod.GoodReductionHeights.HglueHlead
import P.MilnorWoodMethod.GoodReductionHeights.PrincipalFinite
import P.MilnorWoodMethod.GoodReductionHeights.HglueHzero
import P.MilnorWoodMethod.GoodReductionHeights.FormHeightCharZero
import P.MilnorWoodMethod.GoodReductionHeights.HsplitHrange
import P.MilnorWoodMethod.GoodReductionHeights.FactorialMulDivCancel
import P.MilnorWoodMethod.GoodReductionHeights.PointForms
import P.MilnorWoodMethod.GoodReductionHeights.SubalgebraAdjoin
import P.MilnorWoodMethod.GoodReductionHeights.BiUnionMinpoly
import P.MilnorWoodMethod.GoodReductionHeights.FormsMembershipHimage
import P.MilnorWoodMethod.GoodReductionHeights.GenusCondition

namespace Arithmetic.MilnorWood.Cone
open CoversAndRothBounds

theorem compactnessRegSpecialise : DomIntegralIdentityFinFaceData :=
  have h := isAlgebraicAdjoin
  have aevalEqPolynomial := charZeroCharZeroOfInjectiveAlgebra_6
  have common := bGtHconn bGt
  have cardBound := hrangeHdisc h.openPartialHomeomorphEqTarget qualitativeNaturalAbc
  have proj := bGtFderivCondition bGt common
  have levels := CoeffCondition.factorialConditionMonicCondition bGt
  ⟨bGt, filterTopBGt, h.logInProof_20, h.spanBound_3, aevalEqPolynomial, powIffMemABound, finiteTypeSubalgebra powIffMemABound, idealSpan_15,
    hcDerivationIdentity, boundOneLeAbs aevalEqPolynomial powIffMemABound hcDerivationIdentity, containsSpecialLinear_3,
    bGt_3 bGt h.cover qualitativeNaturalAbc cardBound (mvPolynomialAeval_17 qualitativeNaturalAbc cardBound)
      (hrangeSubalgebra h.bounded qualitativeNaturalAbc) (pointsHrange h.rankLePow h.toSubringLocalRing qualitativeNaturalAbc),
    proj, connectedSpaceInProof memClosureIffNhdsNotNonemptyIffEq common preMvPolynomial
      (hSpaceHchart (elimSubsetAdjoin aevalEqPolynomial) preMvPolynomial) keyOpenPartialHomeomorph mvPolynomialAlgebraMap_4 proj,
    inlIdentityExpBound, common,
    bGtMean bGt (connectedMvPolynomial bGt.locInProof_2.subalgebraBall bGt.sliceInProof_3 memClosureIffNhdsNotNonemptyIffEq),
    bGtCommon bGt common, ballUniv, bGtSubmodule bGt, levels.level, levels.bound,
    levels.cocyclesInProof, levels.valuationIdentity_19, levels.rangeMemNonunits,
    Core.filterInProof_2.top bGt cardEqGenus filterTopBGt Core.coreInProof_3 levels.level levels.constantCoeffEqAlgebraMap⟩

theorem principalWeightsHlCommon : FilterConditionBasisCondition :=
  principalWeights univImage_9 lenInProof_6 subsetAdjoinDivNeZero valuationValuationLeOneIff hlCommon
    principalBGt coverExp arithmeticCone consCGt levelHzero
    isomorphicDifferentiableOn hglueHlead principalFinite hglueHzero formHeightCharZero_2 compactnessRegSpecialise

theorem hsplitHrange : SystemCondition_2 := hsplitHrange_2 principalWeightsHlCommon

theorem genusInProof_5 : GenusImpl.SystemCharZeroCondition_2 :=
  genusCondition_5 factorialMulDivCancel pointForms (subalgebraAdjoin GenusImpl.NormalForms.hnormPull) biUnionMinpoly
    formsMembershipHimage

end Arithmetic.MilnorWood.Cone
