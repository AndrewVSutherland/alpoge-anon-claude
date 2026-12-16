import P.MilnorWoodMethod.GoodReductionHeights.FilterTop
import P.MilnorWoodMethod.HolomorphicFormNorms.GenusRootArithmetic2
import P.PointedCurveHeights.PointedCurveCells.ExistsMvPolynomialAeval
import P.PointedCurveHeights.CellHeightBounds.Filter
import P.MilnorWoodMethod.GoodReductionHeights.Genus
import P.PointedCurveHeights.RootDifferenceHeights.HeightOneSpectrumNatGenerator

namespace Arithmetic.MilnorWood.GenusImpl
open Cone

theorem factorialConditionMonicCondition : ArithmeticGenusCondition := CellHeightBounds.filterInProof_2.top bGt (CoeffCondition.factorialConditionMonicCondition bGt).constantCoeffEqAlgebraMap CoversAndRothBounds.univIdentity_4 NormalForms.framePre

theorem cellConditionSystem : CellCondition System.CharZeroIsPointCondition :=
  factorialConditionMonicCondition.2.2.1 bGt (CoeffCondition.factorialConditionMonicCondition bGt).constantCoeffEqAlgebraMap NormalForms.framePre factorialConditionMonicCondition.1 genusInProof_5
    (MetricBallCondition.genusRootArithmetic (CoeffCondition.factorialConditionMonicCondition bGt).constantCoeffEqAlgebraMap NormalForms.framePre RootMonodromy.filterInProof_2.nestedInProof RootMonodromy.filterInProof_8) filterTop
    filterTop_2

theorem formsImpl : CellCondition System.SubgroupCoreConditionCondition := fun g S Q co cell pos h =>
  hsplitHrange Q (factorialConditionMonicCondition.1 g S Q co cell pos h) (cellConditionSystem g S Q co cell pos h)

end Arithmetic.MilnorWood.GenusImpl
