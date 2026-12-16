import P.PointedCurveHeights.CurvesDiscsAndForms.HeightTransfer
import P.MilnorWoodMethod.HolomorphicFormNorms.CellsTop
import P.PointedCurveHeights.PointedCurveNormalForms.FramePre
import P.MilnorWoodMethod.HolomorphicFormNorms.GermMeromorphicAt
import P.MilnorWoodMethod.HolomorphicFormNorms.RankLeMinpoly
import P.MilnorWoodMethod.HolomorphicFormNorms.LenAnalyticAt
import P.MilnorWoodMethod.HolomorphicFormNorms.EquivOfMinpoly
import P.MilnorWoodMethod.HolomorphicFormNorms.FiniteTypeIffQuotientMvPolynomial
import P.MilnorWoodMethod.HolomorphicFormNorms.MapSmul
import P.MilnorWoodMethod.HolomorphicFormNorms.MapMul
import P.MilnorWoodMethod.RootMonodromy.FilterOrder
import P.MilnorWoodMethod.GoodReductionHeights.Genus

namespace Arithmetic.MilnorWood.MarkedCurves
open GenusImpl.MetricBallCondition GenusImpl.NormalForms

theorem pointHeight (r : ArithmeticGenusCondition) (iooNeHasDerivAt : SubmoduleMvPolynomialCondition_3.BirationalData) (towerImpl : MetricDistPData → IsDomainCharZeroCondition_2)
    (size : MetricDistPData → TopologicalSpaceEvalIdentity) : ValuationConditionJumpCondition_3 := by
  obtain ⟨point, -, powMemO, -, existsMvPolynomialAeval_3, maximalInProof_2, height, weights, last, -⟩ := r
  exact lastBGt existsMvPolynomialAeval_3 maximalInProof_2 Cone.genusInProof_5 (iooNeHasDerivAt.top ⟨(CoeffCondition.factorialConditionMonicCondition bGt).constantCoeffEqAlgebraMap, framePre, point, powMemO,
    hCompOver, rootArithmetic_2, lenAnalyticAt rootArithmetic_2, finiteTypeIffQuotientMvPolynomial, cellsRootIff framePre,
    cellsFilter framePre (equivOfMinpolyInProof RootMonodromy.filterInProof_2.nestedInProof RootMonodromy.filterInProof_8 rootArithmetic_2)⟩) (towerImpl point)
    (size point) weights Cone.hsplitHrange height last

end Arithmetic.MilnorWood.MarkedCurves
