import P.MilnorWoodMethod.NormalCrossingCharts.MemClosureIffNhdsNotNonemptyIffEq
import P.MilnorWoodMethod.NormalCrossingCharts.ConnectedMvPolynomial
import P.MilnorWoodMethod.NormalCrossingCharts.BGtHconn
import P.MilnorWoodMethod.NormalCrossingCharts.HconnHlift
import P.MilnorWoodMethod.NormalCrossingCharts.BGtMean
import P.MilnorWoodMethod.NormalCrossingCharts.BGtMod
import P.MilnorWoodMethod.NormalCrossingCharts.BGtCommon
import P.MilnorWoodMethod.NormalCrossingCharts.BallUniv
import P.MilnorWoodMethod.NormalCrossingCharts.NullAevalMap
import P.MilnorWoodMethod.NormalCrossingCharts.BGtCommon2
import P.MilnorWoodMethod.NormalCrossingCharts.BGtPoint
import P.MilnorWoodMethod.NormalCrossingCharts.BGtSubmodule
import P.MilnorWoodMethod.NormalCrossingCharts.BGtCommon3

namespace Arithmetic.MilnorWood.CoversAndRothBounds

theorem bGtLoc (bGt : ModelCondition) (point : TopologicalSpaceCharpolyIdentity) : CombCondition :=
  sumMemSubmodule_3 bGt.locInProof_2.subalgebraBall memClosureIffNhdsNotNonemptyIffEq connectedMvPolynomial bGtHconn hconnHlift bGtMean
    bGtMod bGtCommon ballUniv nullAevalMap bGtCommon_4 bGtPoint
    bGtSubmodule bGtCommon_5 bGt point

end Arithmetic.MilnorWood.CoversAndRothBounds
