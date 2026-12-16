import P.PointedCurveHeights.CurvesDiscsAndForms.PlaneModel

namespace Arithmetic.MilnorWood.PlaneCurves
open GenusImpl.NormalForms

def ArithmeticCondition_83 : Prop := IsAlgClosedIsHomogeneousCondition → MatrixDetCondition_8 → NumberFieldFinrankCondition_15

def MonotoneMonotoneConditionCondition : Prop := SubmoduleConditionDetCondition → MvPolynomialIsHomogeneousCondition_25

def ArithmeticCondition_448 : Prop := SubmoduleConditionDetCondition → ValuationSubringTranscendentalPair

def ArithmeticCondition_437 : Prop := SubmoduleConditionDetCondition → IsDomainIsDiscreteValuationRing

def ArithmeticCondition_149 : Prop := IsAlgClosedIsHomogeneousCondition → MeasurableSetAnalyticAtCondition

def ArithmeticCondition_481 : Prop := IsAlgClosedIsHomogeneousCondition → MeasurableSetAnalyticAtCondition → IsHomogeneousIsSmoothFormCondition

def ArithmeticCondition_350 : Prop := TopIntSmulSubData → IsHomogeneousEvalCondition_3

def ArithmeticCondition_558 : Prop := IsHomogeneousEvalCondition_3 → IsAlgClosedIdealCondition_2

def LiftEtaleCoordinatesCondition : Prop := IsAlgClosedIsHomogeneousCondition → FamCardCondition

def ArithmeticCondition_490 : Prop := IsHomogeneousEvalCondition_3 → FamCardCondition → SubmoduleFieldSubmoduleOfCarrier

def PlaneModelCondition : Prop := TopIntSmulSubData → SubmoduleFieldSubmoduleOfCarrier → PlaneModelImpl

def PlaneModelCondition_2 : Prop := TopIntSmulSubData → IsHomogeneousEvalCondition_3 → FamCardCondition → PlaneModelImpl → IsAlgClosedIsIntegrallyClosed

def ArithmeticCondition_574 : Prop := TopIntSmulSubData → IsDomainIsIntegrallyClosedCondition_2

def ArithmeticCondition_433 : Prop := TopIntSmulSubData → IsDomainIsIntegrallyClosedCondition_2 → NumberFieldCondition_19

def ArithmeticCondition_362 : Prop := TopIntSmulSubData → NumberFieldCondition_19 → NumberFieldCondition_18

def PlaneModelCondition_3 : Prop := TopIntSmulSubData → IsHomogeneousEvalCondition_3 → IsAlgClosedIdealCondition_2 → PlaneModelImpl → IsAlgClosedIsIntegrallyClosed → IsDomainIsIntegrallyClosedCondition_2 → NumberFieldCondition_19 →
    CellData

def CellDataCondition_3 : Prop := CoversAndRothBounds.NumberFieldLogHeightCondition_7 → CoversAndRothBounds.NumberFieldFinitePlaceCondition → NumberFieldFinrankCondition_15 → MvPolynomialIsHomogeneousCondition_25 → ValuationSubringTranscendentalPair →
    IsDomainIsDiscreteValuationRing → IsHomogeneousIsSmoothFormCondition → CellData → GenusMaxCondition

def LiftPairConditionCondition : Prop := GenusMaxCondition → EffectiveCaseTorsionCondition

structure BirationalData : Prop where
  matIsHomogeneous : IsAlgClosedIsHomogeneousCondition
  matrixIsWeightedHomogeneous : MatrixDetCondition_8
  discriminant : ArithmeticCondition_83
  lastIdentity : SubmoduleConditionDetCondition
  pointedInProof_7 : MonotoneMonotoneConditionCondition
  nodal : ArithmeticCondition_448
  pointedInProof_5 : ArithmeticCondition_437
  pairwiseEqInjOn : ArithmeticCondition_149
  pointedInProof_6 : ArithmeticCondition_481
  pointedInProof_2 : ArithmeticCondition_350
  position : ArithmeticCondition_558
  kernel : LiftEtaleCoordinatesCondition
  cech : ArithmeticCondition_490
  pointedInProof_3 : PlaneModelCondition
  pointedInProof_4 : PlaneModelCondition_2
  pointedInProof : ArithmeticCondition_574
  powOneAlgebraMap : ArithmeticCondition_433
  grpProper_2 : ArithmeticCondition_362
  pointed : PlaneModelCondition_3
  pointedInProof_8 : CellDataCondition_3
  szpiroCount : LiftPairConditionCondition

theorem BirationalData.top (s : BirationalData)
    (restrictInProof_7 : CoversAndRothBounds.NumberFieldLogHeightCondition_7)
    (maximalInProof_5 : CoversAndRothBounds.NumberFieldFinitePlaceCondition)
    (cells : TopIntSmulSubData) : EffectiveCaseTorsionCondition ∧ NumberFieldCondition_18 := by
  have matIsHomogeneous : IsAlgClosedIsHomogeneousCondition := s.matIsHomogeneous
  have matrixIsWeightedHomogeneous : MatrixDetCondition_8 := s.matrixIsWeightedHomogeneous
  have discriminant : NumberFieldFinrankCondition_15 := s.discriminant matIsHomogeneous matrixIsWeightedHomogeneous
  have lastIdentity : SubmoduleConditionDetCondition := s.lastIdentity
  have pointedInProof_7 : MvPolynomialIsHomogeneousCondition_25 := s.pointedInProof_7 lastIdentity
  have nodal : ValuationSubringTranscendentalPair := s.nodal lastIdentity
  have pointedInProof_5 : IsDomainIsDiscreteValuationRing := s.pointedInProof_5 lastIdentity
  have pairwiseEqInjOn : MeasurableSetAnalyticAtCondition := s.pairwiseEqInjOn matIsHomogeneous
  have pointedInProof_6 : IsHomogeneousIsSmoothFormCondition := s.pointedInProof_6 matIsHomogeneous pairwiseEqInjOn
  have pointedInProof_2 : IsHomogeneousEvalCondition_3 := s.pointedInProof_2 cells
  have position : IsAlgClosedIdealCondition_2 := s.position pointedInProof_2
  have kernel : FamCardCondition := s.kernel matIsHomogeneous
  have cech : SubmoduleFieldSubmoduleOfCarrier := s.cech pointedInProof_2 kernel
  have pointedInProof_3 : PlaneModelImpl := s.pointedInProof_3 cells cech
  have pointedInProof_4 : IsAlgClosedIsIntegrallyClosed := s.pointedInProof_4
    cells pointedInProof_2 kernel pointedInProof_3
  have pointedInProof : IsDomainIsIntegrallyClosedCondition_2 := s.pointedInProof cells
  have powOneAlgebraMap : NumberFieldCondition_19 := s.powOneAlgebraMap cells pointedInProof
  have grpProper_2 : NumberFieldCondition_18 := s.grpProper_2 cells powOneAlgebraMap
  have pointed : CellData := s.pointed
    cells pointedInProof_2 position pointedInProof_3 pointedInProof_4 pointedInProof powOneAlgebraMap
  have pointedInProof_8 : GenusMaxCondition := s.pointedInProof_8
    restrictInProof_7 maximalInProof_5 discriminant pointedInProof_7 nodal pointedInProof_5 pointedInProof_6 pointed
  have szpiroCount : EffectiveCaseTorsionCondition := s.szpiroCount pointedInProof_8
  exact ⟨szpiroCount, grpProper_2⟩

end Arithmetic.MilnorWood.PlaneCurves
