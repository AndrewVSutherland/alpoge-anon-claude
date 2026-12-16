module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.NumberFieldTopFormModelCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual

structure DualDualConeConditionFreeRingData : Prop where
  dualInProof_13 : Dual.CharZeroAlgebraMapCondition
  dualInProof_6 : Dual.CharZeroMatrixCondition
  dualInProof_32 : Dual.ArithmeticAbelianHeightsCondition_24
  dualInProof_30 : Dual.IsAlgebraicValuationCondition_3
  dualInProof_38 : Dual.ValuationIsCompositumCondition
  dualInProof_9 : Dual.ConeCondition_2
  dualInProof_19 : Dual.PrimeIsPrimitiveRootCondition
  dualInProof_25 : Dual.ValuationAdjoinCondition
  dualInProof_26 : Dual.ValuationComapCondition_3
  dualInProof_54 : Dual.ValuationComapCondition_2
  dualInProof_23 : Dual.ArithmeticConditionCondition_5
  dualInProof_57 : Dual.ArithmeticAbelianHeightsCondition_18
  dualInProof_59 : Dual.AdjoinRangeCondition_6
  dualInProof_10 : Dual.ArithmeticConditionCondition_2
  dualInProof_63 : Dual.ValuationAlgebraMapCondition_2
  digits : Dual.IndicatorIdentitySubmoduleZModLink
  dualInProof_61 : Dual.UpdateCondition
  dualInProof_62 : Dual.ValuationFinrankCondition
  lift : Dual.Lift
  dualInProof_50 : Dual.ValuationCondition_6
  dualInProof_71 : Dual.PrimeFinrankCondition
  dualInProof_51 : Dual.ArithmeticAbelianHeightsCondition_46
  dualInProof_44 : Dual.ValuationComapCondition
  dualInProof_69 : Dual.ValuationCondition_23
  dualInProof_22 : Dual.ContinuousEtaleCoordinatesCondition
  dualInProof_52 : Dual.CardRelIndexCondition
  dualInProof_43 : Dual.IntermediateFieldRangeCondition
  dualInProof_64 : Dual.RelIndexCondition_5
  dualInProof_67 : Dual.AddSubgroupIntermediateField_2
  dualInProof_58 : Dual.AddSubgroupCondition_5
  commutator : Dual.AddSubgroupCondition_4
  dualInProof_7 : Dual.AddSubgroupRangeConditionCondition
  dualInProof_8 : Dual.TopFormModelCoordCondition
  dualInProof_70 : Dual.FiniteDimensionalAlgebraMapCondition
  dualInProof_27 : Dual.RelIndexCondition_4
  dualInProof_39 : Dual.RelIndexCondition_3
  dualInProof_15 : Dual.RelIndexCondition_2
  dualInProof_16 : Dual.ContinuousSurjectiveCondition
  dualInProof_11 : Dual.NumberFieldCondition_8
  logBound_18 : Dual.IntermediateFieldFiniteDimensional_4
  dualInProof_28 : Dual.SubalgebraValuationCondition_2
  dualInProof_68 : Dual.ValuationNumberFieldCondition
  dualInProof_33 : Dual.FractionalIdealSmoothMultipliers
  dualInProof_49 : Dual.TopFormModelHeightOneSpectrum
  dualInProof_65 : Dual.TopFormModelCoeffCondition_3
  dualInProof_34 : Dual.NumberFieldTopFormModelCondition_11
  dualInProof_55 : Dual.TopFormModelFractionalIdealCondition
  compare : Dual.DepMatrixCondition
  dualInProof_18 : Dual.TopFormModelCoeffCondition_2
  dualInProof_31 : Dual.CountableRangeCondition
  dualInProof_37 : Dual.BijectiveConditionDenseRange
  dualInProof_41 : Dual.MatrixEvenCondition
  dualInProof_24 : Dual.ArithmeticAbelianHeightsCondition_41
  specIdentity : Dual.FilterCondition
  dualInProof_4 : Dual.DerivationValuationCondition
  dualInProof_66 : Dual.ExpConditionCondition_5
  dualInProof_14 : Dual.MatrixSiegelCondition_74
  dualInProof_29 : Dual.ArithmeticAbelianHeightsCondition_44
  dualInProof_60 : Dual.ArithmeticAbelianHeightsCondition_51
  dualInProof_45 : Dual.SurjectiveNsmulAddMonoidHomCondition
  dualInProof_36 : Dual.ExpConditionCondition_3
  dualInProof_40 : Dual.AddSubgroupBijectiveCondition
  dualInProof_35 : Dual.NumberFieldAbelianVarietyCondition_2
  dualInProof_42 : Dual.CharZeroIsIntegralCondition
  dualInProof_56 : Dual.NumberFieldAbelianVarietyCondition_8
  dualInProof_47 : Dual.AddSubgroupIntermediateField
  dualInProof_12 : Dual.NumberFieldMvPolynomialCondition_12
  dualInProof : Dual.ArithmeticAbelianHeightsCondition_27
  dualInProof_21 : Dual.ArithmeticAbelianHeightsCondition_81
  dualInProof_46 : Dual.TopFormModelRegularCondition
  dualInProof_3 : Dual.NumberFieldAbelianVarietyCondition
  small : Dual.MatrixDerivationCondition

def ArithmeticAbelianHeightsCondition_465 : Prop := ∃ R C, IntermediateFieldNumberField R C

def FilterConditionFreeRingCondition_4 : Prop :=
  DualDualConeConditionFreeRingData → ArithmeticAbelianHeightsCondition_6 → FilterCondition_8 → FilterCondition_7 → FreeRing → FilterCondition_9 → IsAlgClosedValuationCondition → ValuationFilterCondition_2
def FilterConditionFreeRingCondition : Prop :=
  DualDualConeConditionFreeRingData → ArithmeticAbelianHeightsCondition_6 → FilterCondition_7 → FilterCondition_9 → ArithmeticAbelianHeightsCondition_23 → ArithmeticAbelianHeightsCondition_15 → CoeffFrameCondition
def FilterConditionFreeRingCondition_12 : Prop :=
  DualDualConeConditionFreeRingData → MetricDistPData → TopologicalSpaceNoetherianSpace → NumberFieldAbelianVarietyCondition_9 → NumberFieldAbelianVarietyCondition_5
def FilterConditionFreeRingCondition_3 : Prop :=
  DualDualConeConditionFreeRingData → ValuationSubringCondition_10 → UnivAlgebraMapCondition → IsAlgClosedValuationCondition
def ArithmeticAllDegreesFormCondition_4 : Prop :=
  DualDualConeConditionFreeRingData → ArithmeticAbelianHeightsCondition_6 → UnivAlgebraMapCondition → FilterCondition_7 → FreeRing → FilterCondition_9 → FilterCondition_6 → FilterCondition_5 → ArithmeticAbelianHeightsCondition_23 → ValuationFilterCondition
def FilterConditionFreeRingCondition_5 : Prop :=
  DualDualConeConditionFreeRingData → ArithmeticAbelianHeightsCondition_6 → MetricDistPData → ArithmeticAbelianHeightsCondition_125 → NumberFieldAbelianVarietyCondition_10
def FilterConditionFreeRingCondition_11 : Prop :=
  DualDualConeConditionFreeRingData → SubfieldAlgebraMapCondition_2
def FilterConditionFreeRingCondition_10 : Prop :=
  DualDualConeConditionFreeRingData → ValuationSubringCondition_10 → FilterCondition_8 → FilterCondition_7 → FreeRing → FilterAppendCondition
def ValuationConditionFilterCondition_3 : Prop :=
  DualDualConeConditionFreeRingData → FilterAppendCondition → ValuationCondition_25
def FilterConditionCondition_21 : Prop :=
  DualDualConeConditionFreeRingData → SubfieldAlgebraMapCondition_2 → SubfieldAlgebraMapCondition
def FilterConditionCondition_24 : Prop :=
  DualDualConeConditionFreeRingData → IsAlgClosedIsSeparableCondition → FilterCondition_8
def TagConditionCondition_4 : Prop :=
  DualDualConeConditionFreeRingData → IsAlgClosedIsSeparableCondition
def TagConditionCondition_2 : Prop :=
  DualDualConeConditionFreeRingData → NumberFieldAbelianVarietyCondition_9
def ValuationConditionCondition_52 : Prop :=
  DualDualConeConditionFreeRingData → NumberFieldAbelianVarietyCondition_5 → SubalgebraValuationCondition_4 → SubComapBoundInfLeDepData → RegularOnValuationCondition → AlgHomFilterCondition → FunctionFieldAlgebraMapCondition_2
def ValuationConditionFilterCondition_2 : Prop :=
  DualDualConeConditionFreeRingData → MetricDistPData → TagCondition_2
def ValuationConditionFilterCondition : Prop :=
  DualDualConeConditionFreeRingData → ArithmeticAbelianHeightsCondition_6 → ArithmeticAbelianHeightsCondition_23 → PrimeCharPCondition_13
def ValuationConditionFilterCondition_5 : Prop :=
  DualDualConeConditionFreeRingData → RegularOnValuationCondition → TopFormModelCoeffCondition
def ValuationConditionFilterCondition_4 : Prop :=
  DualDualConeConditionFreeRingData → ArithmeticAbelianHeightsCondition_6 → ArithmeticAbelianHeightsCondition_23 → ValuationCondition_25 → SubfieldAlgebraMapCondition_2 → SubfieldClosureCondition_2 → SubfieldAlgebraMapCondition → ValuationCondition_28
def FilterConditionFreeRingCondition_9 : Prop :=
  DualDualConeConditionFreeRingData → ValuationSubringCondition_10
def FilterConditionFreeRingCondition_13 : Prop :=
  DualDualConeConditionFreeRingData → FilterCondition_8 → FilterCondition_6
def FilterConditionFreeRingCondition_6 : Prop :=
  DualDualConeConditionFreeRingData → ValuationSubringCondition_10 → FilterCondition_7 → FreeRing
def FreeRingFilterConditionCondition : Prop :=
  DualDualConeConditionFreeRingData → FreeRing → FilterCondition_9
def FilterConditionFreeRingCondition_7 : Prop :=
  DualDualConeConditionFreeRingData → IsAlgClosedIsSeparableCondition → FilterCondition_7
def FilterConditionFreeRingCondition_8 : Prop :=
  DualDualConeConditionFreeRingData → FilterCondition_8 → FilterCondition_7 → FreeRing → FilterCondition_5
def FilterConditionFreeRingCondition_2 : Prop :=
  DualDualConeConditionFreeRingData → ArithmeticAbelianHeightsCondition_6 → UnivAlgebraMapCondition → FilterCondition_7 → FreeRing → FilterCondition_6 → ValuationCondition_25 → ArithmeticAbelianHeightsCondition_23 → ValuationCondition_28 →
  ValuationFilterCondition_2 → ValuationFilterCondition → CoeffFrameCondition → AlgHomFilterCondition
def ArithmeticAbelianHeightsCondition_309 : Prop :=
  DualDualConeConditionFreeRingData → SubalgebraValuationCondition
def TagConditionCondition_8 : Prop :=
  DualDualConeConditionFreeRingData → SubalgebraValuationCondition → FiniteDimensionalValuationCondition → SubalgebraValuationCondition_4
def TagConditionCondition : Prop :=
  DualDualConeConditionFreeRingData → MetricDistPData
def TagConditionCondition_5 : Prop :=
  DualDualConeConditionFreeRingData → ArithmeticAbelianHeightsCondition_6 → MetricDistPData → IsAlgClosedIsSeparableCondition → AbelianVarietyFunctionFieldCondition_2
def TagConditionCondition_6 : Prop :=
  DualDualConeConditionFreeRingData → MatrixReindexCondition
def TagConditionCondition_7 : Prop :=
  DualDualConeConditionFreeRingData → MatrixReindexCondition → ArithmeticAbelianHeightsCondition_6 → ArithmeticAbelianHeightsCondition_125
def TagConditionCondition_3 : Prop :=
  DualDualConeConditionFreeRingData → TagCondition_2 → NumberFieldAbelianVarietyCondition_10 → AbelianVarietyFunctionFieldCondition_2 → PrimeCharPCondition_13 → ArithmeticAbelianHeightsCondition_465 → SubComapBoundInfLeDepData
def ArithmeticAbelianHeightsCondition_237 : Prop :=
  DualDualConeConditionFreeRingData → RegularOnValuationCondition
def ArithmeticAbelianHeightsCondition_339 : Prop :=
  DualDualConeConditionFreeRingData → TopFormModelSubmoduleCondition
def ArithmeticAbelianHeightsCondition_364 : Prop :=
  DualDualConeConditionFreeRingData → NumberFieldTopFormModelCondition_21
def ArithmeticAbelianHeightsCondition_49 : Prop :=
  DualDualConeConditionFreeRingData → IsAlgClosedIsSeparableCondition → ArithmeticAbelianHeightsCondition_6 → ArithmeticAbelianHeightsCondition_23
def CountingFieldsCondition : Prop :=
  DualDualConeConditionFreeRingData → RingAutAlgebraicNumbersCondition
def ArithmeticAbelianHeightsCondition_230 : Prop :=
  DualDualConeConditionFreeRingData → SubfieldAlgebraMapCondition_2 → RingAutAlgebraicNumbersCondition → SubfieldClosureCondition_2
def ArithmeticAbelianHeightsCondition_317 : Prop :=
  DualDualConeConditionFreeRingData → IsAlgClosedIsSeparableCondition → ArithmeticAbelianHeightsCondition_6
def ArithmeticAbelianHeightsCondition_401 : Prop :=
  DualDualConeConditionFreeRingData → ValuationSubringCondition_10 → UnivAlgebraMapCondition
def ArithmeticAbelianHeightsCondition_382 : Prop :=
  DualDualConeConditionFreeRingData → ArithmeticAbelianHeightsCondition_15
def ArithmeticAbelianHeightsCondition_405 : Prop :=
  DualDualConeConditionFreeRingData → FiniteDimensionalValuationCondition
def ArithmeticAbelianHeightsCondition_404 : Prop :=
  DualDualConeConditionFreeRingData → TopologicalSpaceNoetherianSpace
def ArithmeticAbelianHeightsCondition_19 : Prop := DualDualConeConditionFreeRingData → FunctionFieldAlgebraMapCondition_2 → TopFormModelCoeffCondition → TopFormModelSubmoduleCondition → NumberFieldTopFormModelCondition_21 → IntermediateFieldAlgebraicClosure_13

end Arithmetic.AbelianHeights.SmoothPlaces
