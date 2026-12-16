import P.MilnorWoodMethod.GenericSimpleBranching.LatticeLeading
import P.MilnorWoodMethod.GenericSimpleBranching.Filter2
import P.MilnorWoodMethod.GenericSimpleBranching.Filter
import P.MilnorWoodMethod.GoodReductionHeights.FilterTop

namespace Arithmetic.MilnorWood.MarkedCurves

theorem filterTop (p : MetricDistPData) (t : TopologicalSpaceIsPreconnected) : IsDomainCharZeroCondition_2 :=
  PointsLaurentSeriesTheory.filterInProof_2.top bGt (CoeffCondition.factorialConditionMonicCondition bGt).constantCoeffEqAlgebraMap
    (PointsLaurentSeriesTheory.latticeLeading PointedCurveAlgebra.filterInProof_2 GenusImpl.latticeLeadingFilter GenusImpl.NormalForms.framePre.constantInProof p) t

theorem filterTop_2 (p : MetricDistPData) : TopologicalSpaceEvalIdentity :=
  CardNatAbsCondition.filterInProof_2.top bGt (CardNatAbsCondition.latticeLeading FormsL2Norm.filterInProof_2 bGt groupInProof GenusImpl.latticeLeadingFilter GenusImpl.NormalForms.framePre.constantInProof p)

end Arithmetic.MilnorWood.MarkedCurves
