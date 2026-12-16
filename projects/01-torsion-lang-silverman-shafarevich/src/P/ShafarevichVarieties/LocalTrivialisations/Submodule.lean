import P.ShafarevichVarieties.ProjectiveImmersions.SubmonoidDepCondition
import P.ShafarevichVarieties.LocalTrivialisations.EtaleCoordinatesTargetMap
import P.ShafarevichVarieties.LocalTrivialisations.ChartAtToP
import P.ShafarevichVarieties.LocalTrivialisations.EtaleCoordinatesSourceMap
import P.ShafarevichVarieties.LocalTrivialisations.LiftBijMap
import P.ShafarevichVarieties.LocalTrivialisations.SourceOpenTarget
import P.ShafarevichVarieties.LocalTrivialisations.TwoIsLocallyConstantMap
import P.ShafarevichVarieties.LocalTrivialisations.ValuationCondition
import P.ShafarevichVarieties.LocalTrivialisations.TargetSource
import P.ShafarevichVarieties.LocalTrivialisations.TargetSelfOMap
import P.ShafarevichVarieties.LocalTrivialisations.SelfOfNhdsChartAt
import P.ShafarevichVarieties.LocalTrivialisations.KeyIsOpenMap
import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleZModMap
import P.ShafarevichVarieties.LocalTrivialisations.MatrixPderivGtMap
import P.ShafarevichVarieties.LocalTrivialisations.ArrGtSubmonoidMap
import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleZModCanonicalMap
import P.ShafarevichVarieties.LocalTrivialisations.InjectiveIdentitySubmoduleZModMap
import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleZModCanonicalMap2

namespace ProjectiveVarieties

theorem Hodge.submoduleInProof_592 : Hodge.SubmoduleSourceData where
  submoduleInProof_24 := Hodge.etaleCoordinatesTargetMap_3
  uniformPointsIffValuationSubring := Hodge.aevalIdentityToPMap
  IsOpenConvexCondition := Hodge.etaleCoordinatesSourceMap_2
  InlIdentityReprCondition := Hodge.liftBijMap
  IdealMvPolynomialCondition_2 := Hodge.comapBoundMap
  hMap_35 := Hodge.twoIsLocallyConstantMap
  ContainsSpecialLinearCardCondition_7 := Hodge.isCompactUnivEventuallyForallOfMap
  hMap_51 := Hodge.hOClsMap
  OverIndepCondition := Hodge.targetSelfOMap
  hMap_4 := Hodge.memChartSourceEtaleCoordinatesMap
  hMap_6 := Hodge.keyIsOpenMap
  hMap_26 := Hodge.submoduleZModMap_2
  submonoidCondition_3 := Hodge.matrixPderivGtMap
  hMap_98 := Hodge.arrGtSubmonoidMap
  hMap_97 := Hodge.submoduleZModCanonicalMap
  hMap_82 := Hodge.injectiveIdentitySubmoduleZModMap
  hMap_59 := Hodge.submoduleZModCanonicalMap_2

theorem submoduleInProof_194 (a : ℕ) (ha : 0 < a) : ProjectiveVarietiesCondition_4 a 0 := Hodge.submoduleInProof_592.mvPolynomialIsHomogeneous_2 (Hodge.outSmoothCanonical.submoduleZMod_94 Hodge.matrixAckMembership) a ha

end ProjectiveVarieties
