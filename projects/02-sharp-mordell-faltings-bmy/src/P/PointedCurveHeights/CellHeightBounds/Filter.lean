import P.PointedCurveHeights.CellHeightBounds.BGtTopIdentity
import P.PointedCurveHeights.CellHeightBounds.CellsCell
import P.PointedCurveHeights.CellHeightBounds.RootIffSubtypeMembership
import P.PointedCurveHeights.CellHeightBounds.SumsCells
import P.PointedCurveHeights.CellHeightBounds.CoreBGt
import P.PointedCurveHeights.CellHeightBounds.HtableHgood
import P.PointedCurveHeights.CellHeightBounds.IsIntegralNeZeroMap
import P.PointedCurveHeights.CellHeightBounds.SumsBGt
import P.PointedCurveHeights.CellHeightBounds.CharZeroRingHom
import P.PointedCurveHeights.CellHeightBounds.HcoefComap
import P.PointedCurveHeights.CellHeightBounds.CellsMaximal
import P.PointedCurveHeights.CellHeightBounds.HwMemSingletonIff

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds

theorem filterInProof_2 : BirationalData where
  maximalInProof := hcoefComap
  algebraicIndependentIdentity := rootIffSubtypeMembership
  maximal := isIntegralNeZeroMap
  nestedInProof_4 := charZeroRingHom
  primeConditionDepCoeff := cellsCell_3
  maximalInProof_2 := cellsMaximal
  formallyUnramifiedLocalization := hwMemSingletonIff
  maximalInProof_4 := sumsCells
  tableInProof_3 := htableHgood
  sInfBoundedDegree := bGtTopIdentity
  tableInProof_6 := coreBGt
  maximalInProof_3 := sumsBGt

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
