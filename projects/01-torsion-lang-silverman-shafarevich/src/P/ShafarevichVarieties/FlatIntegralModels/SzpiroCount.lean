import P.ShafarevichVarieties.FlatIntegralModels.SmoothHypersurfacesEffectiveForm4
import P.ShafarevichVarieties.FlatIntegralModels.ComputableConstMap
import P.ShafarevichVarieties.FlatIntegralModels.SmoothHypersurfacesEffectiveForm3
import P.ShafarevichVarieties.FlatIntegralModels.IntegralRingHomMap
import P.ShafarevichVarieties.FlatIntegralModels.ToAlgebraIdealMembershipMap
import P.ShafarevichVarieties.FlatIntegralModels.Hom
import P.ShafarevichVarieties.FlatIntegralModels.SmoothHypersurfacesEffectiveForm
import P.ShafarevichVarieties.FlatIntegralModels.GenFieldMap
import P.ShafarevichVarieties.FlatIntegralModels.SmoothHypersurfacesEffectiveForm2
import P.ShafarevichVarieties.FlatIntegralModels.ProjectiveVarietiesSmooth2
import P.ShafarevichVarieties.FlatIntegralModels.ProjectiveVarietiesSmooth
import P.ShafarevichVarieties.FlatIntegralModels.CutOutInWeight2
import P.ShafarevichVarieties.FlatIntegralModels.ComputableMap
import P.ShafarevichVarieties.ComputableHeightBounds.SubalgebraMatrixCondition
import P.ShafarevichVarieties.DerivationsAtValuations.CanResidueMap

namespace ProjectiveVarieties.W

theorem bGtDegBound : DegBoundPositionResidueData where
  bGt := smoothHypersurfacesEffectiveForm_2
  degBound := computableConstMap
  strictValuation := smoothHypersurfacesEffectiveForm_4
  position := integralRingHomMap
  submoduleIdentity := toAlgebraIdealMembershipMap
  modelCondition_3 := evalIdentityComputableMap
  modelCondition_2 := smoothHypersurfacesEffectiveForm_8
  hMap_62 := genFieldMap
  cut := smoothHypersurfacesEffectiveForm
  order := projectiveVarietiesSmooth_2
  generator := projectiveVarietiesSmooth_3
  cutOutInWeight := cutOutInWeight_5
  szpiroCount := computableMap

theorem smoothCaseFromGoodModels : EffectiveCaseTorsionCondition :=
  hyperbolicGtAck toLexIdentity E.smoothHypersurfacesHeightTransfer.searchInProof bGtDegBound (E.sizedHeightTransfer.effectiveInProof_7 toLexIdentity E.smoothHypersurfacesHeightTransfer) (canResidueMap toLexIdentity) (E.sizedHeightTransfer.effectiveInProof_5 toLexIdentity E.smoothHypersurfacesHeightTransfer)

end ProjectiveVarieties.W
