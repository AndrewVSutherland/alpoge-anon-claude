import P.ShafarevichVarieties.SmoothVarietyCounts.ProjectiveVarieties2
import P.ShafarevichVarieties.SmoothVarietyCounts.IsSaturatedInrBoundMap
import P.ShafarevichVarieties.SmoothVarietyCounts.Local
import P.ShafarevichVarieties.SmoothVarietyCounts.ProjectiveVarietiesMap
import P.ShafarevichVarieties.SmoothVarietyCounts.GenCondition
import P.ShafarevichVarieties.SmoothVarietyCounts.FixedDegree
import P.ShafarevichVarieties.SmoothVarietyCounts.ProjectiveVarieties
import P.ShafarevichVarieties.SmoothVarietyCounts.FixedDegree2
import P.ShafarevichVarieties.SmoothVarietyCounts.HeightTransfer
import P.ShafarevichVarieties.SmoothVarietyCounts.IsIntegralNeZeroMap
import P.ShafarevichVarieties.SmoothVarietyCounts.HeightTransfer2
import P.ShafarevichVarieties.ReductionOfIdeals.NNeValuation
import P.ShafarevichVarieties.FlatIntegralModels.GenFieldMap

namespace ProjectiveVarieties.F

theorem localFixedDegree : IdealConditionGenConditionFixedData where
  idealCondition_17 := projectiveVarieties_36
  genCondition_3 := isSaturatedInrBoundMap
  split := localInProof_3
  hMap_232 := projectiveVarietiesMap_5
  genCondition_4 := genCondition_5
  lLeSubring := fixedDegree_2
  hMap_171 := projectiveVarieties_17
  connected := fixedDegree
  transfer := heightTransfer_3
  maximal := isIntegralNeZeroMap
  natural := heightTransfer_6

theorem smoothHypersurfacesBGt : NumberFieldIdealCondition_2 :=
  connectedInProof ⟨toLexIdentity, D.smoothHypersurfaces_12.bGt, W.genFieldMap toLexIdentity E.smoothHypersurfacesHeightTransfer.searchInProof, D.summandContent_2.proper D.smoothHypersurfaces_12, D.summandContent_2.summand D.smoothHypersurfaces_12⟩
    localFixedDegree

end ProjectiveVarieties.F
