import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.HormanderL2Estimates.ProjectiveVarieties
import P.ShafarevichVarieties.FlatIntegralModels.SzpiroCount
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MonodromyGenerationSmooth
import P.TranscendenceValuations.SeparableDerivations.AddSubgroup
import P.TranscendenceValuations.TranscendenceBasisExistence.UniformBounds2

open UniformBounds.Top

namespace ProjectiveVarieties.B

theorem resolveProjectiveVarieties : RingsProductRootAdaptData :=
  have o := toLexIdentity
  have u := uniformBoundsTop
  have q := valuationSubringMatrixCondition
  have y := resolveProjectiveVarieties_2
  have z := qualitativeNaturalAbc_13
  have l := projectiveVarietiesSmooth
  have w := W.bGtDegBound
  have e := E.smoothHypersurfacesHeightTransfer.searchInProof
  have globalInProof_21 := y.resolve z
  have globalInProof_18 := y.projectiveVarieties_6 z o.smoothHypersurfaces
  have globalInProof_20 := y.qualitativeNaturalAbc_7 z (q.null o) (y.qualitativeNaturalAbc_5 z)
  have globalInProof_17 := y.hMap_152 (q.hMap_50 o) (q.hMap_92 o) (y.qualitativeNaturalAbc_5 z)
    (y.qualitativeNaturalAbc_2 z (y.arithmeticInProof_45 z (y.qualitativeNaturalAbc_3 z) (y.qualitativeNaturalAbc_6 z))) (y.qualitativeNaturalAbc_4 z)
  have hGlobal_4 := q.qMemAlgebraMap o
  have hProjectiveVarietiesIdentity := q.projectiveVarieties_4 o u
  have hProjectiveVarietiesIdentity_2 := q.projectiveVarieties_5 o u hProjectiveVarietiesIdentity
  have reflInProof_11 := q.differentiableAtGtTop o u hGlobal_4 hProjectiveVarietiesIdentity hProjectiveVarietiesIdentity_2
  have hRingsIdentity := q.rings o
  have hGlobal_6 := q.polynomialIdentityFactorial o u
  have hProductIdentity_2 := q.product o u hGlobal_6
  have hRoot := q.root o u
  have hGlobal_12 := q.hMap_40 o
  have hGlobal_10 := q.hMap_76 o
  have residueInProof_2 := q.hMap_18 o
  have placeInProof_32 := q.evalEqZero_6 o
  have argumentInProof_15 := q.pairwiseEqInjOn o
  have reflInProof_12 := q.null o
  have hGlobal := q.maximalIdealEqLog o
  have hGlobal_9 := q.hMap_121 o hGlobal
  have hGlobal_7 := q.hMap_58 o argumentInProof_15 reflInProof_12 hGlobal_9
  have hGlobal_11 := q.hMap_50 o
  have hGlobal_5 := q.hMap_92 o
  have hGlobal_2 := q.hMap_31 o hGlobal_5
  have hLogIdentity_153 := q.logInProof_28 o
  have hConnectedIdentity := q.connected o
  have hclosedInProof_11 := q.bounded o hGlobal_11 hGlobal_2 hLogIdentity_153 hConnectedIdentity globalInProof_20
  have hGlobal_15 := q.hMap_70 o hLogIdentity_153
  have hMatrixConditionIdentity_11 := q.matrixCondition_26 o hGlobal_11 hGlobal_2 hLogIdentity_153
  have hGlobal_13 := q.polynomialMvPolynomial_8 o
  have hDerivationConditionIdentity_4 := q.derivationCondition_5 o
  have hGlobal_16 := q.isLocallyConstantInProof_2 o hGlobal_11 hGlobal_5 globalInProof_17
  have isWeightedHomogeneous_33 := q.line o hGlobal_11 hGlobal_2 hGlobal_5 hLogIdentity_153 globalInProof_17
  have hDerivationConditionIdentity := q.derivationCondition_9 o hLogIdentity_153
  have hDerivationConditionIdentity_2 := q.derivationCondition_8 o hRingsIdentity hLogIdentity_153 hGlobal_16 isWeightedHomogeneous_33 hDerivationConditionIdentity hDerivationConditionIdentity_4
  have hDerivationConditionIdentity_3 := q.derivationCondition_3 o hGlobal_13 hDerivationConditionIdentity_4 hDerivationConditionIdentity_2
  have hGlobal_3 := q.toAddEquivInProof o u
  have hGlobal_8 := q.hMap_71 o
  have hGlobal_14 := q.hMap_38 o
  have la := w.bGt o e
  have fractionRingAlgebraMap := w.modelCondition_2 o e la (w.modelCondition_3 o e la (w.degBound o e) (w.strictValuation o e)
    (w.position o e (E.sizedHeightTransfer.effectiveInProof_7 o E.smoothHypersurfacesHeightTransfer)) (w.submoduleIdentity o e))
  have isUnitComap := w.cut o e la (w.hMap_62 o e)
  ⟨o, u, reflInProof_11, hRingsIdentity, hProductIdentity_2, hRoot, hGlobal_12, hGlobal_10, residueInProof_2, globalInProof_21, placeInProof_32, hGlobal_7,
    hGlobal_11, hGlobal_2, hLogIdentity_153, hclosedInProof_11, globalInProof_18, hGlobal_15, hMatrixConditionIdentity_11, hDerivationConditionIdentity_3, hGlobal_3,
    hGlobal_4, hProjectiveVarietiesIdentity, hProjectiveVarietiesIdentity_2, hGlobal_8, hGlobal_14,
    l.hMap_49 o.sat o.gen o.cramer o.radical o.globalInProof_5 o.hYEqZero o.solutions o.reg
      (l.generatesInProof_2 o.gen o.radical o.adjoinEqTop_2 o.hYEqZero o.solutions o.reg), SmoothHypersurfaces.domProjectiveVarieties.glue, SmoothHypersurfaces.monodromyGenerationSmooth, la,
    isUnitComap, fractionRingAlgebraMap, w.order o e, w.cutOutInWeight o e la fractionRingAlgebraMap isUnitComap (w.generator o e residueInProof_2 (w.order o e)), uniformBounds_13, uniformBounds_23, uniformBounds_17, uniformBounds_68,
    uniformBounds_10, uniformBounds_21, uniformBoundsGeneralPosition, fun k K _ c _ _ _ g => UniformBounds.IsEquivIffValLeOneFgAdjoinOfFiniteTheory.uniformBounds_36 uniformBounds_5 uniformBounds_10 uniformBounds_8 uniformBounds_50 uniformBounds_14 k K c g⟩

end ProjectiveVarieties.B
