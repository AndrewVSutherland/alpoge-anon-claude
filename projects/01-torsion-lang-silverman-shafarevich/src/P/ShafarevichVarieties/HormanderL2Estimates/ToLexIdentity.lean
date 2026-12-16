import P.ShafarevichVarieties.HypersurfaceFiniteness.CompactnessRegSpecialise
import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData

namespace ProjectiveVarieties

theorem compactnessReg : SmoothHypersurfaces.SmoothHypersurfacesSubmoduleChart ∧ SubalgebraIsFractionRingCondition_2 :=
  have z := SmoothHypersurfaces.explicitBounds_15
  have y := SmoothHypersurfaces.framesData
  have f := SmoothHypersurfaces.domProjectiveVarieties
  have ev := y.submonoidCondition_2 z.openPartialHomeomorphEqTarget z.birationalInProof z.birationalInProof_2 z.birationalInProof_7 f.smoothHypersurfaces
  have be := y.below z.birationalInProof_11 z.birationalInProof_12 (y.mvPolynomialDistinct z.birationalInProof_10)
  ⟨⟨y.smoothHypersurfaces_2 z.compactness, y.smoothHypersurfaces_6 z.compactnessInProof,
    y.flowInProof z.integralFilter_2 (y.reg z.evaluation f.smoothHypersurfaces) y.compactnessInProof_2, y.submoduleChart z.logInProof_20 f.smoothHypersurfaces,
    y.globalInProof_8 z.equivFinIsIntegral z.birationalInProof_9 ev (y.hMap_77 z.birationalInProof_4) be y.explicitConstantsForm⟩,
    framesData.globalInProof_8 z.equivFinIsIntegral z.birationalInProof_9 ev (framesData.hMap_77 z.birationalInProof_4) be y.explicitConstantsForm⟩

theorem toLexIdentity : CramerGeneratesSolutionsGlobalData := starIdentityLift SmoothHypersurfaces.domProjectiveVarieties compactnessReg.1 (SmoothHypersurfaces.Hodge.injectiveIdentityMemBallIffNormMap SmoothHypersurfaces.Hodge.andMono) compactnessReg.2 projectiveVarietiesSmooth domProjectiveVarieties projectiveVarietiesDerive

end ProjectiveVarieties
