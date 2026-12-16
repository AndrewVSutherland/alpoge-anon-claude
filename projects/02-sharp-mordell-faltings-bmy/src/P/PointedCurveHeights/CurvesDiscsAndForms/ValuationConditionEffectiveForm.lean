import P.MilnorWoodMethod.HolomorphicFormNorms.PointHeight
import P.MilnorWoodMethod.GenericSimpleBranching.FilterTop
import P.PointedCurveHeights.CurvesDiscsAndForms.PreRoot
import P.PointedCurveHeights.MarkedCurveCells.Filter
import P.MilnorWoodMethod.HolomorphicFormNorms.GenusRootArithmetic
import P.MilnorWoodMethod.RootMonodromy.FilterTop

namespace Arithmetic.MilnorWood.MarkedCurves

theorem factorialConditionMonicCondition : ArithmeticGenusCondition := ProofTable.filterInProof_2.top (coreInProof_3 bGt (CoeffCondition.factorialConditionMonicCondition bGt).constantCoeffEqAlgebraMap)

theorem valuationConditionEffectiveForm : ValuationConditionJumpCondition_3 :=
  pointHeight factorialConditionMonicCondition SubmoduleMvPolynomialCondition_3.filterInProof_2 (fun p => filterTop p InjectiveElimCondition.filterTop_4) filterTop_2

end Arithmetic.MilnorWood.MarkedCurves
