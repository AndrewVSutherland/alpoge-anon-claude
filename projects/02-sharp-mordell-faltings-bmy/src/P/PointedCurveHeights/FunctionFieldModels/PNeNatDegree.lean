import P.PointedCurveHeights.FunctionFieldModels.Filter2
import P.PointedCurveHeights.FunctionFieldModels.CellsRootIff
import P.PointedCurveHeights.FunctionFieldModels.Filter
import P.PointedCurveHeights.PointedCurveNormalForms.FramePre
import P.PointedCurveHeights.CellHeightBounds.Filter

namespace Arithmetic.MilnorWood.Field.LaurentSeriesOrderTheory
open GenusImpl.NormalForms (framePre)

theorem degreeLeGenus : CastPosDefCondition := filterInProof_2.top framePre Field.filterInProof_2.closure (Field.filterInProof_2.haveIPrime Field.filterInProof_2.closure)

theorem pNeNatDegree_2 : NumberFieldSubalgebraCondition_9 := cellsRootIff_4 framePre (GenusImpl.CellHeightBounds.filterInProof_2.algebraicIndependentIdentity framePre) degreeLeGenus

end Arithmetic.MilnorWood.Field.LaurentSeriesOrderTheory
