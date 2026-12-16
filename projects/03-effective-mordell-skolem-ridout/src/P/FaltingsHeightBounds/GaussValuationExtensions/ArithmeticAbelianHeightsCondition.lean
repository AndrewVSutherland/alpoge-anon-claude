module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MatrixDerivationCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Neron

def ConeConditionCondition_13 : Prop := CharZeroMatrixCondition → CharZeroAlgebraMapCondition
def ConeConditionCondition_7 : Prop := CharZeroMatrixCondition
def ConeConditionCondition_9 : Prop := CharZeroMatrixCondition → CharZeroAlgebraMapCondition → ArithmeticAbelianHeightsCondition_24
def ConeConditionCondition_10 : Prop := IsAlgebraicValuationCondition_3
def ConeConditionCondition_15 : Prop := IsAlgebraicValuationCondition_3 → ValuationIsCompositumCondition
def ConeConditionCondition : Prop := ConeCondition_2
def ArithmeticAbelianHeightsCondition_322 : Prop := PrimeIsPrimitiveRootCondition
def ArithmeticAbelianHeightsCondition_394 : Prop := ValuationAdjoinCondition
def ArithmeticAbelianHeightsCondition_334 : Prop := ValuationComapCondition_3
def ArithmeticAbelianHeightsCondition_251 : Prop := CharZeroMatrixCondition → PrimeIsPrimitiveRootCondition → ValuationAdjoinCondition → ValuationComapCondition_3 → ValuationComapCondition_2
def ConeConditionCondition_5 : Prop := CharZeroMatrixCondition → PrimeIsPrimitiveRootCondition → ArithmeticConditionCondition_5
def ConeConditionCondition_8 : Prop := CharZeroMatrixCondition → PrimeIsPrimitiveRootCondition → ArithmeticAbelianHeightsCondition_18
def ConeConditionCondition_6 : Prop := IsAlgebraicValuationCondition_3 → PrimeIsPrimitiveRootCondition → AdjoinRangeCondition_6
def ConeConditionCondition_2 : Prop :=
  CharZeroMatrixCondition → PrimeIsPrimitiveRootCondition → ValuationAdjoinCondition → ValuationComapCondition_2 → ArithmeticConditionCondition_5 → ArithmeticAbelianHeightsCondition_18 → AdjoinRangeCondition_6 → ArithmeticConditionCondition_2
def ConeConditionCondition_3 : Prop :=
  CharZeroMatrixCondition → IsAlgebraicValuationCondition_3 → ConeCondition_2 → PrimeIsPrimitiveRootCondition → ValuationAdjoinCondition → ValuationComapCondition_3 → ValuationComapCondition_2 → ValuationAlgebraMapCondition_2
def LiftConeConditionCondition_7 : Prop := PrimeIsPrimitiveRootCondition → IndicatorIdentitySubmoduleZModLink
def LiftConeConditionCondition_5 : Prop := CharZeroMatrixCondition → PrimeIsPrimitiveRootCondition → UpdateCondition
def LiftConeConditionCondition_6 : Prop := CharZeroMatrixCondition → PrimeIsPrimitiveRootCondition → ValuationFinrankCondition
def LiftConeConditionCondition : Prop :=
  CharZeroMatrixCondition → CharZeroAlgebraMapCondition → IsAlgebraicValuationCondition_3 → PrimeIsPrimitiveRootCondition → ValuationComapCondition_3 → ValuationComapCondition_2 → ArithmeticConditionCondition_2 → ValuationAlgebraMapCondition_2 →
  IndicatorIdentitySubmoduleZModLink → UpdateCondition → ValuationFinrankCondition → Lift
def ConeConditionLiftCondition : Prop := ValuationIsCompositumCondition → ConeCondition_2 → ValuationAdjoinCondition → ValuationComapCondition_3 → ValuationCondition_6
def LiftCondition_223 : Prop := Lift → PrimeFinrankCondition
def LiftCondition_235 : Prop := PrimeIsPrimitiveRootCondition → ArithmeticConditionCondition_2 → Lift → ValuationCondition_6 → ArithmeticAbelianHeightsCondition_46
def ValuationConditionCondition_49 : Prop := CharZeroMatrixCondition → ValuationComapCondition
def ValuationConditionCondition_50 : Prop := CharZeroMatrixCondition → ArithmeticAbelianHeightsCondition_24 → ArithmeticConditionCondition_5 → ArithmeticConditionCondition_2 → ValuationComapCondition → ValuationCondition_23
def ArithmeticAbelianHeightsCondition_329 : Prop := CharZeroAlgebraMapCondition → ContinuousEtaleCoordinatesCondition
def ArithmeticAbelianHeightsCondition_375 : Prop := CardRelIndexCondition
def ArithmeticAbelianHeightsCondition_376 : Prop := IntermediateFieldRangeCondition
def ArithmeticAbelianHeightsCondition_228 : Prop := RelIndexCondition_5
def ArithmeticAbelianHeightsCondition_332 : Prop := IntermediateFieldRangeCondition → RelIndexCondition_5 → AddSubgroupIntermediateField_2
def ArithmeticAbelianHeightsCondition_236 : Prop := RelIndexCondition_5 → AddSubgroupCondition_5
def ArithmeticAbelianHeightsCondition_349 : Prop := RelIndexCondition_5 → AddSubgroupIntermediateField_2 → AddSubgroupCondition_5 → AddSubgroupCondition_4
def ArithmeticAbelianHeightsCondition_75 : Prop := ContinuousEtaleCoordinatesCondition → PrimeFinrankCondition → ArithmeticAbelianHeightsCondition_46 → CardRelIndexCondition → IntermediateFieldRangeCondition → AddSubgroupCondition_4 → AddSubgroupRangeConditionCondition
def ArithmeticAbelianHeightsCondition_359 : Prop := TopFormModelCoordCondition
def ArithmeticAbelianHeightsCondition_270 : Prop := CharZeroMatrixCondition → TopFormModelCoordCondition → FiniteDimensionalAlgebraMapCondition
def ArithmeticAbelianHeightsCondition_235 : Prop := RelIndexCondition_4
def ArithmeticAbelianHeightsCondition_380 : Prop := TopFormModelCoordCondition → RelIndexCondition_4 → RelIndexCondition_3
def ArithmeticAbelianHeightsCondition_298 : Prop := TopFormModelCoordCondition → RelIndexCondition_2
def ArithmeticAbelianHeightsCondition_54 : Prop := CharZeroMatrixCondition → CharZeroAlgebraMapCondition → ArithmeticAbelianHeightsCondition_24 → ContinuousSurjectiveCondition
def ArithmeticAbelianHeightsCondition_241 : Prop := IsAlgebraicValuationCondition_3 → NumberFieldCondition_8
def ArithmeticAbelianHeightsCondition_268 : Prop := IntermediateFieldFiniteDimensional_4
def ArithmeticAbelianHeightsCondition_387 : Prop := CharZeroMatrixCondition → ValuationIsCompositumCondition → PrimeIsPrimitiveRootCondition → RelIndexCondition_2 → IntermediateFieldFiniteDimensional_4 → SubalgebraValuationCondition_2
def ArithmeticAbelianHeightsCondition_331 : Prop := RelIndexCondition_2 → NumberFieldCondition_8 → IntermediateFieldFiniteDimensional_4 → ValuationNumberFieldCondition
def ArithmeticAbelianHeightsCondition_264 : Prop := CharZeroMatrixCondition → CharZeroAlgebraMapCondition → NumberFieldCondition_8 → SubalgebraValuationCondition_2 → FractionalIdealSmoothMultipliers
def ArithmeticAbelianHeightsCondition_295 : Prop := CharZeroMatrixCondition → TopFormModelHeightOneSpectrum
def ArithmeticAbelianHeightsCondition_348 : Prop := CharZeroMatrixCondition → CharZeroAlgebraMapCondition → ArithmeticConditionCondition_2 → ValuationNumberFieldCondition → TopFormModelCoeffCondition_3
def ArithmeticAbelianHeightsCondition_356 : Prop := NumberFieldTopFormModelCondition_11
def ArithmeticAbelianHeightsCondition_389 : Prop := NumberFieldCondition_8 → TopFormModelHeightOneSpectrum → TopFormModelCoeffCondition_3 → NumberFieldTopFormModelCondition_11 → TopFormModelFractionalIdealCondition
def FilterConditionCondition : Prop := NumberFieldCondition_8 → IntermediateFieldFiniteDimensional_4 → TopFormModelCoordCondition → RelIndexCondition_2 → FractionalIdealSmoothMultipliers → TopFormModelFractionalIdealCondition → DepMatrixCondition
def FilterConditionCondition_16 : Prop := CharZeroMatrixCondition → CharZeroAlgebraMapCondition → TopFormModelCoordCondition → NumberFieldCondition_8 → IntermediateFieldFiniteDimensional_4 → TopFormModelCoeffCondition_2
def FilterConditionCondition_28 : Prop := CountableRangeCondition
def FilterConditionCondition_27 : Prop := BijectiveConditionDenseRange
def FilterConditionCondition_20 : Prop := MatrixEvenCondition
def FilterConditionCondition_13 : Prop := BijectiveConditionDenseRange → ArithmeticAbelianHeightsCondition_41
def FilterConditionCondition_3 : Prop := BijectiveConditionDenseRange → FilterCondition
def FilterConditionCondition_2 : Prop := CountableRangeCondition → BijectiveConditionDenseRange → FilterCondition → DerivationValuationCondition
def FilterConditionCondition_11 : Prop := CountableRangeCondition → BijectiveConditionDenseRange → MatrixEvenCondition → FilterCondition → DerivationValuationCondition → ExpConditionCondition_5
def FilterConditionCondition_23 : Prop := MatrixSiegelCondition_74
def FilterConditionCondition_8 : Prop := BijectiveConditionDenseRange → FilterCondition → DerivationValuationCondition → ExpConditionCondition_5 → MatrixSiegelCondition_74 → ArithmeticAbelianHeightsCondition_44
def FilterConditionCondition_17 : Prop := CountableRangeCondition → BijectiveConditionDenseRange → MatrixEvenCondition → FilterCondition → DerivationValuationCondition → ArithmeticAbelianHeightsCondition_51
def FilterConditionCondition_12 : Prop := CountableRangeCondition → BijectiveConditionDenseRange → MatrixEvenCondition → FilterCondition → DerivationValuationCondition → SurjectiveNsmulAddMonoidHomCondition
def FilterConditionCondition_25 : Prop := IntermediateFieldRangeCondition → BijectiveConditionDenseRange → DerivationValuationCondition → ExpConditionCondition_3
def FilterConditionCondition_18 : Prop := BijectiveConditionDenseRange → AddSubgroupBijectiveCondition
def FilterConditionCondition_5 : Prop := NumberFieldAbelianVarietyCondition_2
def FilterConditionCondition_9 : Prop := CharZeroIsIntegralCondition
def FilterConditionCondition_26 : Prop :=
  CountableRangeCondition → BijectiveConditionDenseRange → MatrixEvenCondition → FilterCondition → DerivationValuationCondition → ExpConditionCondition_3 → NumberFieldAbelianVarietyCondition_2 → CharZeroIsIntegralCondition →
  NumberFieldAbelianVarietyCondition_8
def FilterConditionCondition_6 : Prop := CountableRangeCondition → BijectiveConditionDenseRange → MatrixEvenCondition → FilterCondition → DerivationValuationCondition → ExpConditionCondition_3 → AddSubgroupIntermediateField
def ArithmeticAbelianHeightsCondition_360 : Prop := BijectiveConditionDenseRange → CharZeroIsIntegralCondition → NumberFieldMvPolynomialCondition_12
def ValuationConditionCondition_51 : Prop :=
  CharZeroMatrixCondition → CharZeroAlgebraMapCondition → TopFormModelCoordCondition → RelIndexCondition_2 → NumberFieldCondition_8 → NumberFieldMvPolynomialCondition_12 → MatrixSiegelCondition_72 → MatrixSiegelCondition_71 →
  MatrixSiegelCondition_116 → MatrixSiegelCondition_58 → MatrixSiegelCondition_95 → ArithmeticAbelianHeightsCondition_27
def ValuationConditionCondition_39 : Prop := CharZeroMatrixCondition → CharZeroAlgebraMapCondition → TopFormModelCoordCondition → FiniteDimensionalAlgebraMapCondition → ContinuousSurjectiveCondition → ArithmeticAbelianHeightsCondition_81
def ValuationConditionCondition_38 : Prop := CharZeroMatrixCondition → CharZeroAlgebraMapCondition → TopFormModelCoordCondition → RelIndexCondition_2 → NumberFieldCondition_8 → IntermediateFieldFiniteDimensional_4 → TopFormModelRegularCondition
def ValuationConditionCondition_7 : Prop :=
  ValuationCondition_23 → CardRelIndexCondition → IntermediateFieldRangeCondition → AddSubgroupRangeConditionCondition → FiniteDimensionalAlgebraMapCondition → RelIndexCondition_4 → RelIndexCondition_3 → ContinuousSurjectiveCondition →
  ArithmeticAbelianHeightsCondition_41 → ArithmeticAbelianHeightsCondition_44 → ArithmeticAbelianHeightsCondition_51 → SurjectiveNsmulAddMonoidHomCondition → AddSubgroupBijectiveCondition → NumberFieldAbelianVarietyCondition_8 → AddSubgroupIntermediateField →
  ArithmeticAbelianHeightsCondition_27 → ArithmeticAbelianHeightsCondition_81 → NumberFieldAbelianVarietyCondition
def CharZeroValuationSubringCondition_6 : Prop := MatrixDerivationCondition

def EvenCondition_2 : Prop := ContinuousEtaleCoordinatesCondition → TopFormModelCoordCondition → RelIndexCondition_2 → NumberFieldCondition_8 → ContinuousSurjectiveCondition → DepMatrixCondition → TopFormModelCoeffCondition_2 →
  NumberFieldMvPolynomialCondition_12 → NumberFieldAbelianVarietyCondition → MatrixDerivationCondition → ∀ (R : ℕ → ℕ → ℕ) (C C₀ C₃ : ℕ → ℕ → ℕ → ℕ) (M₂ : ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ),
    IntermediateFieldNumberField R C → (∀ g n, 0 < R g n ∧ Even (R g n) ∧ M₂ (8 * g) ∣ R g n) →
    (MatrixSiegelCondition_75 M₂ fun g M => C₂ g M) → EventuallyFunctionFieldCondition C₀ →
    (∀ g n d, C g n d + C₂ (8 * g) (R g n) + 1 ≤ C₃ g n d ∧ C₀ g n d ≤ C₃ g n d) → EventuallyFunctionFieldCondition_2 C₃
def ArithmeticAbelianHeightsCondition_28 : Prop := TopFormModelCoordCondition → TopFormModelRegularCondition → NumberFieldAbelianVarietyCondition → MatrixDerivationCondition → ∀ R C, IntermediateFieldNumberField R C → AllVarietiesOccurInFamilies
def ArithmeticAbelianHeightsCondition_212 : Prop := IsNeronIsProperCondition → NumberFieldTopFormModelCondition_5 → ∀ C, EventuallyFunctionFieldCondition_2 C →
  StableNeronHeightWith C ∧ ERealFinrankCondition C

end Arithmetic.AbelianHeights.Dual
