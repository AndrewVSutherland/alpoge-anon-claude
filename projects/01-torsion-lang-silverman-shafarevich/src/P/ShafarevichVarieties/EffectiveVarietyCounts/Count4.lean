import P.ShafarevichVarieties.EffectiveVarietyCounts.CanTopMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.IntegrableGtNeIffMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.IntegrableGtNeIffMap2
import P.ShafarevichVarieties.EffectiveVarietyCounts.LevelCBMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.ValuationBoundNeTopMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.EffectiveData
import P.ShafarevichVarieties.EffectiveVarietyCounts.MoreRow
import P.ShafarevichVarieties.EffectiveVarietyCounts.HscalarExistsCongrMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.EffectiveData2
import P.ShafarevichVarieties.EffectiveVarietyCounts.TopSmoothHypersurfacesMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.MapNeZeroRootMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.FactorialZeroLeOne
import P.ShafarevichVarieties.EffectiveVarietyCounts.TopIdealIdentityMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.AlgebraMapToAlgebraMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.SubtypeInjectiveIsHomogeneousMonomial
import P.ShafarevichVarieties.EffectiveVarietyCounts.AddBoundPderivGtMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.PrimrecComputable
import P.ShafarevichVarieties.EffectiveVarietyCounts.LogDetComputableMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.ConstMap2
import P.ShafarevichVarieties.EffectiveVarietyCounts.CenterInvariant
import P.ShafarevichVarieties.EffectiveVarietyCounts.MapsComputableMap2
import P.ShafarevichVarieties.EffectiveVarietyCounts.ComputableFactorialMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.FinAlgebraMapMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.MatrixIdentityMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.BGtCutMap
import P.ShafarevichVarieties.GeneralTypeCase.GeneralTypeCase
import P.ShafarevichVarieties.ComputableHeightBounds.ComputableGc
import P.ShafarevichVarieties.EffectiveVarietyCounts.ComputableExistsEqLeft
import P.ShafarevichVarieties.SmoothVarietyCounts.SmoothHypersurfacesBGt
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.Count
import P.TranscendenceValuations.ValuationIntegrality.UniformPointsGeneralPosition
import P.ShafarevichVarieties.EffectiveVarietyCounts.EraseEquivFin

open SmoothHypersurfaces.EffectiveFormImpl

namespace ProjectiveVarieties.K

theorem gaugeLevelCBMap : C.GaugeEffectiveData where
  gauge := C.canTopMap
  hMap_87 := C.integrableGtNeIffMap_2
  dualInProof_17 := C.integrableGtNeIffMap
  hMap_80 := C.levelCBMap
  hMap_99 := C.valuationBoundNeTopMap
  effectiveData_2 := C.effectiveData_6
  effectiveData_4 := C.filterMapInProof
  effectiveData := C.hscalarExistsCongrMap
  effectiveData_7 := C.effectiveData_3
  hMap_160 := C.topSmoothHypersurfacesMap
  hMap_244 := C.mapNeZeroRootMap
  hMap_192 := C.computableFactorialMap
  hMap_101 := C.topIdealIdentityMap
  hMap_136 := C.algebraMapToAlgebraMap
  hMap_85 := C.ackMembershipElimMap_2
  hMap_200 := C.addBoundPderivGtMap
  computableCondition_61 := C.computableCondition_23
  hMap_100 := C.logDetComputableMap
  hMap_116 := C.constMapInProof
  hMap_125 := C.computableConstMap_4
  hMap_106 := C.mapsComputableMap
  hMap_141 := C.computableFactorialMap_2
  hMap_91 := C.finAlgebraMapMap
  effective := C.matrixIdentityMap
  inst := C.bGtCutMap

theorem uniformPointsTop : C.ConductorGenConditionEffectiveData :=
  have o := toLexIdentity
  have e := E.smoothHypersurfacesHeightTransfer
  have l := E.sizedHeightTransfer
  have b := B.domProjectiveVarieties
  have rangeLeStar := B.resolveProjectiveVarieties
  have nlImpl := l.effectiveInProof_7 o e
  have existsCastSubmatrix := b.effectiveInProof rangeLeStar
  have ib := b.effectiveInProof_6 rangeLeStar
  have ge := UniformPoints.Top.uniformPointsGeneralPosition (UniformPoints.eraseEquivFin SmoothHypersurfaces.explicitBounds_15.logInProof_20)
  ⟨rangeLeStar, e, nlImpl, l.conductor o e nlImpl (l.hMap_84 o e), l.shafarevichVarietiesIffRoot o e, l.genCondition o e, l.effectiveInProof_13 o e nlImpl,
    l.effectiveInProof_12 o e (l.effectiveInProof_14 o e), l.effectiveInProof_14 o e, l.effectiveInProof_5 o e, l.effectiveInProof_10 o e, ib, existsCastSubmatrix, b.effectiveInProof_2 rangeLeStar, b.idealIdentity_8 rangeLeStar,
    b.effectiveInProof_11 rangeLeStar existsCastSubmatrix (b.effectiveInProof_2 rangeLeStar) (b.dualInProof_9 rangeLeStar) (b.hMap_118 rangeLeStar (b.hMap_153 rangeLeStar ib)) (b.hMap_138 rangeLeStar),
    valuationSubringMatrixCondition.injectiveMvPolynomial o uniformBoundsTop rangeLeStar.hMap_18, valuationSubringMatrixCondition.effectiveInProof_8 o uniformBoundsTop (valuationSubringMatrixCondition.aevalIdentityWittVector o) rangeLeStar.hMap_18,
    SmoothHypersurfaces.domProjectiveVarieties.traceDual o.smoothHypersurfaces_5, SmoothHypersurfaces.monodromyGeneration.hull SmoothHypersurfaces.monodromyGeneration.ratFunc_51, ge.1, ge.2.2⟩

theorem effectiveData_5 : C.EffectiveData :=
  have f := E.subalgebraMatrixCondition
  have l := E.sizedHeightTransfer
  ⟨f, l.effectiveInProof_4 f, l.effectiveInProof_3 f, l.effectiveInProof_9 f (l.effectiveInProof_4 f) (l.effectiveInProof_3 f)⟩

theorem sizedArithmeticCondition : CharZeroIntermediateFieldCondition_17 :=
  sizedInProof_7 E.smoothHypersurfacesHeightTransfer.sized E.smoothHypersurfacesHeightTransfer.searchInProof_6 (arithmeticCondition_15 Arithmetic.BombieriLang.algebraicClosureInProof_3 SmoothHypersurfaces.explicitBounds_15.compactness)

theorem arithmeticPoints_6 : PrimrecNumberFieldCondition := arithmeticPoints_2 primrecNatAdd isOpenCommMap (aevalElimMap isOpenCommMap) (inlInrPairIdentityMap E.smoothHypersurfacesHeightTransfer.searchInProof_5) Arithmetic.PointsImpl.towerCondition

end ProjectiveVarieties.K

namespace ProjectiveVarieties.CompactnessTopTheory

theorem evalLtTaylor : CharZeroIntermediateFieldCondition_2 :=
  have z := SmoothHypersurfaces.explicitBounds_15
  K.ProjectiveVarietiesCondition_3.addGt_16 toLexIdentity E.smoothHypersurfacesHeightTransfer E.subalgebraMatrixCondition E.sizedHeightTransfer (irredInProof_5 toLexIdentity) (projectiveVarietiesDerive.lieEqIsNilpotent toLexIdentity.aevalInProof)
    (projectiveVarietiesDerive.hMap_54 toLexIdentity.toInrGtFlowData toLexIdentity.globalInProof_4) ⟨submoduleInProof_194, matrixRadicalTangent SmoothHypersurfaces.domProjectiveVarieties (framesData.submonoidCondition_5 z.birationalInProof_2
      (Arithmetic.Hyperbolic.filterInProof_2.birationalInProof_6 z.birationalInProof z.openPartialHomeomorphEqTarget)) projectiveVarietiesSmooth domProjectiveVarieties,
      matrixRadicalArrGt SmoothHypersurfaces.domProjectiveVarieties ProjectiveVarieties.compactnessReg.1 (SmoothHypersurfaces.Hodge.injectiveIdentityMemBallIffNormMap SmoothHypersurfaces.Hodge.andMono) ProjectiveVarieties.compactnessReg.2 projectiveVarietiesSmooth domProjectiveVarieties, K.sizedArithmeticCondition⟩
    idealSheafData_3.1 K.fieldsArithmetic K.arithmeticPoints_6 B.resolveProjectiveVarieties.cutOutInWeight B.resolveProjectiveVarieties.bGt F.smoothHypersurfacesBGt

theorem projectiveVarieties_2 : FieldCase.CharZeroIntermediateFieldCondition := (F.hyperbolicGtAck B.resolveProjectiveVarieties.bGt F.smoothHypersurfacesBGt).2.2
  (K.GeneralPositionImpl.schemeSettingTop K.uniformPointsTop K.effectiveData_5 K.gaugeLevelCBMap (E.sizedHeightTransfer.search E.subalgebraMatrixCondition) B.smoothHypersurfacesExplicitBounds K.fieldsArithmetic K.sizedArithmeticCondition K.arithmeticPoints_6)

theorem countImpl : GeneralTypeCase.CountImpl := (G.hyperbolicGtAck K.idealIdentity_36 K.chartAtInProof_2).1 projectiveVarieties_2

end ProjectiveVarieties.CompactnessTopTheory
