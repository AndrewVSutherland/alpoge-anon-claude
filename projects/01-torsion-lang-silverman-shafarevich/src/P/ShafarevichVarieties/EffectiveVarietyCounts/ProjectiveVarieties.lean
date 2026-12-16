import P.ShafarevichVarieties.EffectiveVarietyCounts.ComputableSuccMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.ComputableCondition
import P.ShafarevichVarieties.EffectiveVarietyCounts.ConstMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.Count3
import P.ShafarevichVarieties.EffectiveVarietyCounts.MapsComputableMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.ProjectiveVarieties2
import P.ShafarevichVarieties.EffectiveVarietyCounts.ProjectiveVarieties3
import P.ShafarevichVarieties.EffectiveVarietyCounts.MatrixIdentityMap2
import P.ShafarevichVarieties.EffectiveVarietyCounts.AddBoundInjectiveIdentityMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.Count4

namespace ProjectiveVarieties.L

theorem countPInProof : ComputableConditionCountPData where
  hMap_231 := computableSuccMap
  computableCondition_28 := computableCondition_36
  hMap_224 := constMapInProof_2
  hMap_229 := computableConstMap_3
  hMap_175 := mapsComputableMap_2
  hMap_194 := projectiveVarieties_16
  hMap_228 := projectiveVarieties_31
  countP := matrixIdentityMap_2
  projectiveVarieties_2 := addBoundInjectiveIdentityMap

end ProjectiveVarieties.L

theorem ProjectiveVarieties.GeneralCase.projectiveVarieties_2 : ProjectiveVarieties.GeneralCase.General :=
  have o := ProjectiveVarieties.K.idealIdentity_36
  have q := ProjectiveVarieties.K.chartAtInProof_2
  have l := q.hMap_105 o
  have c := q.chartAt o l
  ProjectiveVarieties.L.summandContent ProjectiveVarieties.K.uniformPointsTop ProjectiveVarieties.K.effectiveData_5 ProjectiveVarieties.K.gaugeLevelCBMap ProjectiveVarieties.L.countPInProof (ProjectiveVarieties.E.sizedHeightTransfer.search ProjectiveVarieties.E.subalgebraMatrixCondition) ProjectiveVarieties.B.smoothHypersurfacesExplicitBounds ProjectiveVarieties.K.fieldsArithmetic
    ProjectiveVarieties.K.sizedArithmeticCondition ProjectiveVarieties.K.arithmeticPoints_6 ProjectiveVarieties.F.smoothHypersurfacesBGt (q.hMap_126 o l c (q.hMap_137 o l c))
    (q.hMap_148 o l c (q.hMap_137 o l c) (q.expansionInProof_2 o) (q.hMap_128 o)) (q.hMap_127 o l) (q.pick o)
