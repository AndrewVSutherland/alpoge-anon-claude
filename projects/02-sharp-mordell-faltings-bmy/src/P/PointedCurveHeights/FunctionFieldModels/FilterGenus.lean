import P.PointedCurveHeights.FunctionFieldModels.Filter
import P.PointedCurveHeights.FunctionFieldModels.Filter2
import P.PointedCurveHeights.PointedCurveNormalForms.FramePre
import P.PointedCurveHeights.FunctionFieldModels.SmoothCurveLemmas
import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

namespace Arithmetic.SmoothCurve
open MilnorWood

theorem filterGenus : CellsGenusHaveIPrimeDimensionData :=
  have s := Field.filterInProof_2
  have c := GenusImpl.NormalForms.framePre
  have p := s.haveIPrime s.closure
  ⟨coreInProof_3, c, p, s.dimensionInProof_3 s.closure p, s.cardLeDistBound c s.closure p (s.dimensionInProof_3 s.closure p),
    s.dimension s.closure s.regular,
    s.expansion c s.closure p s.regular coreInProof_3.gEqInl (s.parameter s.closure s.regular coreInProof_3.gEqInl),
    Field.LaurentSeriesOrderTheory.filterInProof_2.top c s.closure p⟩

end Arithmetic.SmoothCurve
