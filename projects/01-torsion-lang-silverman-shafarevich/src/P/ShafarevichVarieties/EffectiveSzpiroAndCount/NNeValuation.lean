import P.ShafarevichVarieties.ComputableHeightBounds.SubalgebraMatrixCondition
import P.ShafarevichVarieties.LocalTrivialisations.Submodule2
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.Count

open SmoothHypersurfaces.EffectiveFormImpl

namespace ProjectiveVarieties.EffectiveCaseImpl

theorem nNeValuation : TorsionImpl :=
  have z := SmoothHypersurfaces.explicitBounds_15
  E.torsionInProof toLexIdentity E.smoothHypersurfacesHeightTransfer E.subalgebraMatrixCondition E.sizedHeightTransfer (irredInProof_5 toLexIdentity) (projectiveVarietiesDerive.lieEqIsNilpotent toLexIdentity.aevalInProof) (projectiveVarietiesDerive.hMap_54 toLexIdentity.toInrGtFlowData toLexIdentity.globalInProof_4)
    ⟨submoduleInProof_194, matrixRadicalTangent SmoothHypersurfaces.domProjectiveVarieties (framesData.submonoidCondition_5 z.birationalInProof_2
      (Arithmetic.Hyperbolic.filterInProof_2.birationalInProof_6 z.birationalInProof z.openPartialHomeomorphEqTarget)) projectiveVarietiesSmooth domProjectiveVarieties,
      matrixRadicalArrGt SmoothHypersurfaces.domProjectiveVarieties ProjectiveVarieties.compactnessReg.1 (SmoothHypersurfaces.Hodge.injectiveIdentityMemBallIffNormMap SmoothHypersurfaces.Hodge.andMono) ProjectiveVarieties.compactnessReg.2 projectiveVarietiesSmooth domProjectiveVarieties,
      sizedInProof_7 E.smoothHypersurfacesHeightTransfer.sized E.smoothHypersurfacesHeightTransfer.searchInProof_6 (arithmeticCondition_15 Arithmetic.BombieriLang.algebraicClosureInProof_3 z.compactness)⟩
    (arithmeticPoints_2 primrecNatAdd isOpenCommMap (aevalElimMap isOpenCommMap) (inlInrPairIdentityMap E.smoothHypersurfacesHeightTransfer.searchInProof_5) Arithmetic.PointsImpl.towerCondition)

end ProjectiveVarieties.EffectiveCaseImpl
