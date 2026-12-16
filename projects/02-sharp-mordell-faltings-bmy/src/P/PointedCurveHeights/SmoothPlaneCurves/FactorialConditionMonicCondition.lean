import P.PointedCurveHeights.PointedCurveNormalForms.FramePre
import P.PointedCurveHeights.RootDifferenceHeights.AlgebraMapLogHeightZero
import P.PointedCurveHeights.RootDifferenceHeights.HeightOneSpectrumNatGenerator
import P.PointedCurveHeights.SmoothPlaneCurves.CellsHcoverAdm
import P.PointedCurveHeights.SmoothPlaneCurves.ProjectiveVarieties
import P.PointedCurveHeights.SmoothPlaneCurves.CellsCoeffIdentity
import P.PointedCurveHeights.SmoothPlaneCurves.DomainHP
import P.PointedCurveHeights.SmoothPlaneCurves.IsHomogeneous2
import P.PointedCurveHeights.SmoothPlaneCurves.AlgebraMapInjective
import P.PointedCurveHeights.SmoothPlaneCurves.MapInvLeTotal
import P.PointedCurveHeights.SmoothPlaneCurves.UnfoldValue
import P.PointedCurveHeights.SmoothPlaneCurves.HHLeOrGt
import P.PointedCurveHeights.SmoothPlaneCurves.EqZeroOrPosTotalDegreeEqZeroIffEqC
import P.PointedCurveHeights.SmoothPlaneCurves.MvPolynomialPush
import P.PointedCurveHeights.SmoothPlaneCurves.HdiscCoprime
import P.PointedCurveHeights.SmoothPlaneCurves.CechCoeff
import P.PointedCurveHeights.SmoothPlaneCurves.CellsCoeff
import P.PointedCurveHeights.SmoothPlaneCurves.FIdentityMeasureTor
import P.PointedCurveHeights.SmoothPlaneCurves.CellsPosition
import P.PointedCurveHeights.SmoothPlaneCurves.IntegralRingHomMap
import P.PointedCurveHeights.SmoothPlaneCurves.HeIdeal
import P.PointedCurveHeights.SmoothPlaneCurves.GIdentityValue
import P.PointedCurveHeights.SmoothPlaneCurves.MvPolynomialIsHomogeneous
import P.PointedCurveHeights.SmoothPlaneCurves.ComputableMap

namespace Arithmetic.MilnorWood.PlaneCurves

theorem filterInProof_2 : BirationalData where
  matIsHomogeneous := mvPolynomialIsHomogeneous_24
  matrixIsWeightedHomogeneous := heIdeal
  discriminant := isHomogeneousInProof_37
  lastIdentity := gIdentityValue
  pointedInProof_7 := unfoldValue
  nodal := mvPolynomialPush
  pointedInProof_5 := algebraMapInjective_4
  pairwiseEqInjOn := projectiveVarieties_7
  pointedInProof_6 := hHLeOrGt
  pointedInProof_2 := cellsCoeffIdentity
  position := integralRingHomMap
  kernel := eqZeroOrPosTotalDegreeEqZeroIffEqC
  cech := hPInProof
  pointedInProof_3 := cechCoeff
  pointedInProof_4 := cellsCoeff
  pointedInProof := hdiscCoprime
  powOneAlgebraMap := mapInvLeTotal
  grpProper_2 := cellsHcoverAdm
  pointed := cellsPosition
  pointedInProof_8 := fIdentityMeasureTor
  szpiroCount := computableMap

theorem factorialConditionMonicCondition : NumberFieldFinrankCondition_15 ∧ CellData ∧ GenusMaxCondition ∧ EffectiveCaseTorsionCondition ∧ NumberFieldCondition_18 := by
  have matIsHomogeneous : IsAlgClosedIsHomogeneousCondition := mvPolynomialIsHomogeneous_24
  have matrixIsWeightedHomogeneous : MatrixDetCondition_8 := heIdeal
  have discriminant : NumberFieldFinrankCondition_15 := isHomogeneousInProof_37 matIsHomogeneous matrixIsWeightedHomogeneous
  have lastIdentity : SubmoduleConditionDetCondition := gIdentityValue
  have pointedInProof_7 : MvPolynomialIsHomogeneousCondition_25 := unfoldValue lastIdentity
  have nodal : ValuationSubringTranscendentalPair := mvPolynomialPush lastIdentity
  have pointedInProof_5 : IsDomainIsDiscreteValuationRing := algebraMapInjective_4 lastIdentity
  have pairwiseEqInjOn : MeasurableSetAnalyticAtCondition := projectiveVarieties_7 matIsHomogeneous
  have pointedInProof_6 : IsHomogeneousIsSmoothFormCondition := hHLeOrGt matIsHomogeneous pairwiseEqInjOn
  have pointedInProof_2 : IsHomogeneousEvalCondition_3 := cellsCoeffIdentity GenusImpl.NormalForms.framePre
  have position : IsAlgClosedIdealCondition_2 := integralRingHomMap pointedInProof_2
  have kernel : FamCardCondition := eqZeroOrPosTotalDegreeEqZeroIffEqC matIsHomogeneous
  have cech : SubmoduleFieldSubmoduleOfCarrier := hPInProof pointedInProof_2 kernel
  have pointedInProof_3 : PlaneModelImpl := cechCoeff GenusImpl.NormalForms.framePre cech
  have pointedInProof_4 : IsAlgClosedIsIntegrallyClosed := cellsCoeff
    GenusImpl.NormalForms.framePre pointedInProof_2 kernel pointedInProof_3
  have pointedInProof : IsDomainIsIntegrallyClosedCondition_2 := hdiscCoprime GenusImpl.NormalForms.framePre
  have powOneAlgebraMap : NumberFieldCondition_19 := mapInvLeTotal GenusImpl.NormalForms.framePre pointedInProof
  have grpProper_2 : NumberFieldCondition_18 := cellsHcoverAdm GenusImpl.NormalForms.framePre powOneAlgebraMap
  have pointed : CellData := cellsPosition
    GenusImpl.NormalForms.framePre pointedInProof_2 position pointedInProof_3 pointedInProof_4 pointedInProof powOneAlgebraMap
  have pointedInProof_8 : GenusMaxCondition := fIdentityMeasureTor
    CoversAndRothBounds.algebraMapLogHeightZero CoversAndRothBounds.univIdentity_4 discriminant pointedInProof_7 nodal pointedInProof_5 pointedInProof_6
    pointed
  have szpiroCount : EffectiveCaseTorsionCondition := computableMap pointedInProof_8
  exact ⟨discriminant, pointed, pointedInProof_8, szpiroCount, grpProper_2⟩

end Arithmetic.MilnorWood.PlaneCurves
