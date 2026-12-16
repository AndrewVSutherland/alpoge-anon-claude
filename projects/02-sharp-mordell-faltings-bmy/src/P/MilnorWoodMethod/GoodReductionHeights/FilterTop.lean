import P.MilnorWoodMethod.GoodReductionHeights.EvaluationPointCount
import P.MilnorWoodMethod.TowerVolumeBounds.Filter
import P.MilnorWoodMethod.LaurentPlaneModels.Filter
import P.MilnorWoodMethod.HolomorphicFormNorms.Filter
import P.MilnorWoodMethod.TowerVolumeBounds.LatticeLeading
import P.PointedCurveHeights.CurvesDiscsAndForms.Congr
import P.MilnorWoodMethod.RotationNumberBounds.FactorialConditionMonicCondition
import P.MilnorWoodMethod.RootMonodromy.FilterOrder
import P.PointedCurveHeights.PointedCurveNormalForms.FramePre

namespace Arithmetic.MilnorWood

theorem coreFilter : TopologicalSpaceTowerConstants_3 :=
  Core.filterInProof_2.top bGt cardEqGenus filterTopBGt Core.coreInProof_3 (CoeffCondition.factorialConditionMonicCondition bGt).level (CoeffCondition.factorialConditionMonicCondition bGt).constantCoeffEqAlgebraMap

namespace GenusImpl

theorem filterTop : IsDomainCharZeroCondition_2 :=
  PointedCurveAlgebra.filterInProof_2.top bGt PointedCurveAlgebra.coreInProof_3 (RootMonodromy.bGt_4 bGt) (RootMonodromy.filterOrder bGt)

theorem latticeLeadingFilter : FormsL2Norm.DegreeMvPolynomialCondition := FormsL2Norm.latticeLeading PointedCurveAlgebra.filterInProof_2 bGt PointedCurveAlgebra.coreInProof_3 (RootMonodromy.bGt_4 bGt)
  NormalForms.framePre Core.coreInProof_3 (CoeffCondition.factorialConditionMonicCondition bGt).constantCoeffEqAlgebraMap

theorem filterTop_2 : TopologicalSpaceEvalIdentity :=
  have h := FormsL2Norm.filterInProof_2.top bGt latticeLeadingFilter groupInProof
  hformHC bGt NormalForms.framePre.constantInProof h.1 h.2

end GenusImpl
end Arithmetic.MilnorWood
