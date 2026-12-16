import P.ShafarevichVarieties.ReductionOfIdeals.Clear
import P.ShafarevichVarieties.ReductionOfIdeals.StarIdentitySubringMap
import P.ShafarevichVarieties.ReductionOfIdeals.TopCharZeroMap
import P.ShafarevichVarieties.ReductionOfIdeals.SmoothHypersurfacesValuationMap
import P.ShafarevichVarieties.ReductionOfIdeals.ProjectiveVarieties5
import P.ShafarevichVarieties.ReductionOfIdeals.InjectiveIdentityInrBoundMap
import P.ShafarevichVarieties.ReductionOfIdeals.ProjectiveVarieties4
import P.ShafarevichVarieties.ReductionOfIdeals.BGtKeyMap
import P.ShafarevichVarieties.ReductionOfIdeals.SatGenMap
import P.ShafarevichVarieties.ReductionOfIdeals.InjectiveIdentityBGtMap
import P.ShafarevichVarieties.FlatIntegralModels.ProjectiveVarieties
import P.ShafarevichVarieties.ReductionOfIdeals.ResidueMove
import P.ShafarevichVarieties.ReductionOfIdeals.ElimAevalMap
import P.ShafarevichVarieties.SmallHeightTwists.Low
import P.ShafarevichVarieties.ReductionOfIdeals.ProjectiveVarieties
import P.ShafarevichVarieties.ReductionOfIdeals.FibTopLt
import P.ShafarevichVarieties.ReductionOfIdeals.ProjectiveVarieties6
import P.ShafarevichVarieties.ReductionOfIdeals.ProjectiveVarieties3
import P.ShafarevichVarieties.ReductionOfIdeals.ProjectiveVarieties2
import P.ShafarevichVarieties.ReductionOfIdeals.OrdIsAlgClosureMap
import P.ShafarevichVarieties.ReductionOfIdeals.CharZeroOfInjectiveAlgebraMapMap
import P.ShafarevichVarieties.ReductionOfIdeals.AlgebraicClosureLt
import P.ShafarevichVarieties.ReductionOfIdeals.ElimMonoDerivationMap
import P.ShafarevichVarieties.ReductionOfIdeals.Frames
import P.ShafarevichVarieties.ReductionOfIdeals.Arithmetic
import P.ShafarevichVarieties.ReductionOfIdeals.EvalIdentityTopMap
import P.ShafarevichVarieties.FlatIntegralModels.SmoothHypersurfacesEffectiveForm4
import P.ShafarevichVarieties.FlatIntegralModels.ComputableConstMap
import P.ShafarevichVarieties.FlatIntegralModels.SmoothHypersurfacesEffectiveForm3
import P.ShafarevichVarieties.FlatIntegralModels.IntegralRingHomMap
import P.ShafarevichVarieties.FlatIntegralModels.ToAlgebraIdealMembershipMap
import P.ShafarevichVarieties.FlatIntegralModels.Hom
import P.ShafarevichVarieties.ComputableHeightBounds.SubalgebraMatrixCondition
import P.ShafarevichVarieties.DerivationsAtValuations.CanResidueMap
import P.ShafarevichVarieties.DerivationsAtValuations.ProjectiveVarietiesMap3
import P.ShafarevichVarieties.RegularPluriforms.ProjectiveVarietiesMap3
import P.ShafarevichVarieties.LocalTrivialisations.Submodule2
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MonodromyGenerationSmooth

open Arithmetic

namespace ProjectiveVarieties.D

theorem summandContent_2 : SummandContentProperSummandData where
  hMap_159 := isAlgebraicFieldIsAlgebraicMap
  hMap_219 := starIdentitySubringMap
  hMap_206 := topCharZeroMap
  hMap_240 := smoothHypersurfacesValuationMap
  summand := projectiveVarieties_24
  content := injectiveIdentityInrBoundMap
  proper := projectiveVarieties_37
  hMap_220 := bGtKeyMap
  hMap_245 := satGenMap
  hMap_233 := injectiveIdentityBGtMap
  hMap_201 := projectiveVarieties_33
  hMap_242 := injectiveIdentityCutMap
  inrIdentity := elimAevalMap
  hMap_207 := genLowMap
  projectiveVarieties_32 := projectiveVarieties_15
  hLtInProof_8 := fibTopLt
  hMap_167 := projectiveVarieties_43
  hMap_178 := projectiveVarieties_39
  hMap_202 := projectiveVarieties_20
  hMap_181 := ordIsAlgClosureMap
  hMap_166 := charZeroOfInjectiveAlgebraMapMap
  linear := algebraicClosureLt

theorem smoothHypersurfaces_12 : SmoothHypersurfacesBGtSummandData :=
  have o := toLexIdentity
  have e := E.smoothHypersurfacesHeightTransfer.searchInProof
  ⟨o, canResidueMap o, SmoothHypersurfaces.monodromyGenerationSmooth, W.smoothHypersurfacesEffectiveForm_2 o e, W.evalIdentityComputableMap o e (W.smoothHypersurfacesEffectiveForm_2 o e)
    (W.computableConstMap o e) (W.smoothHypersurfacesEffectiveForm_4 o e) (W.integralRingHomMap o e (E.sizedHeightTransfer.effectiveInProof_7 o E.smoothHypersurfacesHeightTransfer))
    (W.toAlgebraIdealMembershipMap o e)⟩

theorem arithmeticInProof_163 : CharZeroNumberFieldCondition := arithmeticInProof_219 BombieriLang.hleadAlgebraMap

theorem affineHeightBound_3 : CharZeroIntermediateFieldCondition_18 := evalIdentityTopMap toLexIdentity BombieriLang.towerInProof_10 BombieriLang.ofFiniteNum

theorem evalLtTaylor : ∀ a b, 0 < a → CharZeroMvPolynomialCondition_13 a b → SummandCompactnessTheory.CharZeroIntermediateFieldCondition_2 a b := addGt_16 smoothHypersurfaces_12 summandContent_2 arithmeticInProof_163 affineHeightBound_3

end ProjectiveVarieties.D

namespace ProjectiveVarieties.SummandCompactnessTheory

theorem nNeValuation : TorsionImpl := fun a ha =>
  have z := SmoothHypersurfaces.explicitBounds_15
  D.evalLtTaylor a 0 ha (D.summandContent_2.projectiveVarieties_32 D.smoothHypersurfaces_12 submoduleInProof_194 (matrixRadicalTangent SmoothHypersurfaces.domProjectiveVarieties (framesData.submonoidCondition_5 z.birationalInProof_2
    (Hyperbolic.filterInProof_2.birationalInProof_6 z.birationalInProof z.openPartialHomeomorphEqTarget)) projectiveVarietiesSmooth domProjectiveVarieties)
    (matrixRadicalArrGt SmoothHypersurfaces.domProjectiveVarieties ProjectiveVarieties.compactnessReg.1 (SmoothHypersurfaces.Hodge.injectiveIdentityMemBallIffNormMap SmoothHypersurfaces.Hodge.andMono) ProjectiveVarieties.compactnessReg.2 projectiveVarietiesSmooth domProjectiveVarieties)
    (D.framesInProof_7 toLexIdentity BombieriLang.framesInProof_4 B.mulLeMulOfNonnegRightCastNonneg
      (D.elimMonoDerivationMap toLexIdentity z.compactness BombieriLang.algebraicClosureInProof_3 (projectiveVarietiesMap toLexIdentity))) a ha)

end ProjectiveVarieties.SummandCompactnessTheory
