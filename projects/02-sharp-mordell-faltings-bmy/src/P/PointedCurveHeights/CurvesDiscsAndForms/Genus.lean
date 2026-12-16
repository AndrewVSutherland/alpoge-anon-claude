import P.PointedCurveHeights.CurvesDiscsAndForms.Forms
import P.PointedCurveHeights.CurvesDiscsAndForms.AckGt

namespace Arithmetic.MilnorWood

theorem genusInProof_7 : GenusImpl.AckCondition_4 :=
  (GenusImpl.factorialConditionMonicCondition.2.2.2 CoversAndRothBounds.univIdentity_4 GenusImpl.PointedCurveCells.existsMvPolynomialAeval_3 GenusImpl.factorialConditionMonicCondition.1 GenusImpl.formsImpl Cone.ackGt_3
    GenusImpl.factorialConditionMonicCondition.2.1).1

end Arithmetic.MilnorWood
