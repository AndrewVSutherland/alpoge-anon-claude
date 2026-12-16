import P.ShafarevichVarieties.ReductionOfIdeals.TransitionMapSmoothHypersurfacesMap
import P.ShafarevichVarieties.ReductionOfIdeals.SubmonoidSmoothMap
import P.ShafarevichVarieties.FlatIntegralModels.SmulEqCMulCut
import P.ShafarevichVarieties.RegularPluriforms.TopMvPolynomialMap3
import P.ShafarevichVarieties.SmallHeightTwists.MoveSmulEqCMul
import P.ShafarevichVarieties.GeneralTypeCase.AlgebraicClosureIdealMap
import P.ShafarevichVarieties.GeneralTypeCase.AddBoundRangeIdentityMap
import P.ShafarevichVarieties.FlatIntegralModels.AddBoundRangeIdentityMap
import P.ShafarevichVarieties.GeneralTypeCase.ValuationPowLePowLeft
import P.ShafarevichVarieties.ReductionOfIdeals.ProjectiveVarietiesMap
import P.ShafarevichVarieties.RegularPluriforms.CharZeroCharZeroOfInjectiveAlgebra2
import P.ShafarevichVarieties.GeneralTypeCase.AddBoundInjectiveIdentityMap
import P.ShafarevichVarieties.GeneralTypeCase.ValuationBoundTopMap
import P.ShafarevichVarieties.FlatIntegralModels.OfFieldSubalgebra
import P.ShafarevichVarieties.GeneralTypeCase.ValuationMap
import P.ShafarevichVarieties.GeneralTypeCase.ProjectiveVarietiesMap
import P.ShafarevichVarieties.GeneralTypeCase.ProjectiveVarietiesMap2
import P.ShafarevichVarieties.GeneralTypeCase.DomFinMap
import P.ShafarevichVarieties.GeneralTypeCase.AddBoundArrGtMap
import P.ShafarevichVarieties.GeneralTypeCase.RangeIdentityOverMap
import P.ShafarevichVarieties.GeneralTypeCase.IdealBirationalMap
import P.ShafarevichVarieties.GeneralTypeCase.FinProdFinEquivLw
import P.TranscendenceValuations.SmoothHypersurfaceCharts.AlgebraMapIdentity
import P.ShafarevichVarieties.ReductionOfIdeals.Frames2
import P.ShafarevichVarieties.ReductionOfIdeals.NNeValuation

open Arithmetic

namespace ProjectiveVarieties.K

theorem smoothHypersurfaces_25 : D.ComponentsSummandData where
  hMap_218 := D.transitionMapSmoothHypersurfacesMap
  aevalEqValuationSubring := D.submonoidSmoothMap
  hMap_248 := D.injectiveIdentityLogDetMap
  hMap_176 := D.topMvPolynomialMap_2
  hMap_241 := D.polynomialSingleMembershipMap
  components := D.algebraicClosureIdealMap
  hMap_238 := D.addBoundRangeIdentityMap_2
  hMap_243 := D.addBoundRangeIdentityMap
  hMap_196 := D.algebraMapUniformBoundsMap
  hMap_210 := D.projectiveVarietiesMap_10
  hMap_174 := D.charZeroCharZeroOfInjectiveAlgebra_24
  projectiveVarieties_2 := D.addBoundInjectiveIdentityMap

theorem chartAtInProof_2 : G.ArithmeticPointsLogHeightData where
  hMap_105 := G.valuationBoundTopMap
  chartAt := G.cutRangeIdentityMap
  hMap_137 := G.valuationMap
  hMap_126 := G.projectiveVarietiesMap_12
  expansionInProof_2 := G.projectiveVarietiesMap_16
  hMap_128 := G.domFinMap
  hMap_148 := G.addBoundArrGtMap
  hMap_127 := G.rangeIdentityOverMap
  pick := G.idealBirationalMap
  inst := G.bGtCutMap

theorem idealIdentity_36 : G.EffectiveChartAtData :=
  ⟨idealIdentity_51, valuationSubringMatrixCondition.aevalIdentityWittVector toLexIdentity, valuationSubringMatrixCondition.effectiveInProof_8 toLexIdentity uniformBoundsTop (valuationSubringMatrixCondition.aevalIdentityWittVector toLexIdentity) B.resolveProjectiveVarieties.hMap_18⟩

theorem topAevalFieldsArithmetic : B.MvPolynomialAevalCondition_21 := topAeval fieldsArithmetic ProjectiveVarieties.compactnessReg.1.flowInProof

theorem fieldsArithmeticFrames : D.ProjectiveVarietiesCondition_16 := topPairIdentity fieldsArithmetic (D.framesInProof_7 toLexIdentity BombieriLang.framesInProof_4 B.mulLeMulOfNonnegRightCastNonneg
  (D.elimMonoDerivationMap toLexIdentity SmoothHypersurfaces.explicitBounds_15.compactness BombieriLang.algebraicClosureInProof_3 (projectiveVarietiesMap toLexIdentity)))

end ProjectiveVarieties.K

namespace ProjectiveVarieties.CompactnessTopTheory

theorem reduceInProof : ProjectiveVarietiesCondition_9 := reduceInProof_2 toLexIdentity valuationSubringMatrixCondition projectiveVarietiesDerive idealSheafData_3.1 (K.topLeAddOfNonnegRight K.topAevalFieldsArithmetic)

theorem birationalGtAck : BirationalCase.SzpiroImpl ∧ BirationalCase.NumberFieldHeightOneSpectrum ∧ BirationalCase.NumberFieldHeightOneSpectrum_2 :=
  B.hyperbolicGtAck B.resolveProjectiveVarieties B.domProjectiveVarieties B.smoothHypersurfacesExplicitBounds K.topAevalFieldsArithmetic

theorem summandContentSmoothHypersurfaces_2 : SummandCompactnessTheory.ProjectiveVarietiesCondition_9 := fun a b ha hb =>
  D.evalLtTaylor a b ha (D.summandContent_2.hLtInProof_8 D.smoothHypersurfaces_12 idealSheafData_3.1 K.fieldsArithmeticFrames a b ha hb)

theorem summandContentSmoothHypersurfaces : SummandCompactnessTheory.CharZeroIntermediateFieldCondition :=
  D.summandContent D.smoothHypersurfaces_12 K.idealIdentity_51 D.summandContent_2 K.smoothHypersurfaces_25 D.arithmeticInProof_163 D.affineHeightBound_3 B.smoothHypersurfacesExplicitBounds K.fieldsArithmeticFrames

theorem generalTypeCase : GeneralTypeCase.MvPolynomialTermMonomialIhaCases := (G.hyperbolicGtAck K.idealIdentity_36 K.chartAtInProof_2).2 summandContentSmoothHypersurfaces

theorem generalTypeCase_2 : GeneralTypeCase.CharZeroIdealCondition_2 :=
  K.chartAtInProof_2.inst K.idealIdentity_36 (K.chartAtInProof_2.hMap_105 K.idealIdentity_36) (K.chartAtInProof_2.chartAt K.idealIdentity_36 (K.chartAtInProof_2.hMap_105 K.idealIdentity_36))

end ProjectiveVarieties.CompactnessTopTheory
