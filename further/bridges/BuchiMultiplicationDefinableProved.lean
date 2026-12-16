import Statements.BuchiMultiplicationDefinable
import P.DiophantineApplications.ExplicitConsequences.MultiplesSquaresAndPowers

namespace BuchiMultiplicationDefinableProof

theorem tower_agree : @BuchiMultiplicationDefinable.tower = @AbcStatement.tower := by
  delta BuchiMultiplicationDefinable.tower AbcStatement.tower
  rfl

theorem sharpConstant_agree : @BuchiMultiplicationDefinable.sharpConstant = @Arithmetic.ExplicitConstantsForm.sharpConstant := by
  delta BuchiMultiplicationDefinable.sharpConstant Arithmetic.ExplicitConstantsForm.sharpConstant
  rw [tower_agree]

theorem corollariesInProof_165_agree : @BuchiMultiplicationDefinable.corollariesInProof_165 = @Corollaries.corollariesInProof_165 := rfl

theorem arithmeticAbelianHeights_7_agree : @BuchiMultiplicationDefinable.arithmeticAbelianHeights_7 = @Corollaries.arithmeticAbelianHeights_7 := rfl

theorem corollariesInProof_54_agree : @BuchiMultiplicationDefinable.corollariesInProof_54 = @Corollaries.corollariesInProof_54 := rfl

theorem corollariesInProof_176_agree : @BuchiMultiplicationDefinable.corollariesInProof_176 = @Corollaries.corollariesInProof_176 := rfl

theorem corollariesInProof_96_agree : @BuchiMultiplicationDefinable.corollariesInProof_96 = @Corollaries.corollariesInProof_96 := rfl

theorem corollariesInProof_250_agree : @BuchiMultiplicationDefinable.corollariesInProof_250 = @Corollaries.corollariesInProof_250 := rfl

theorem corollariesInProof_254_agree : @BuchiMultiplicationDefinable.corollariesInProof_254 = @Corollaries.corollariesInProof_254 := rfl

theorem corollariesInProof_91_agree : @BuchiMultiplicationDefinable.corollariesInProof_91 = @Corollaries.corollariesInProof_91 := rfl

theorem corollariesInProof_36_agree : @BuchiMultiplicationDefinable.corollariesInProof_36 = @Corollaries.corollariesInProof_36 := rfl

theorem factorialInProof_8_agree : @BuchiMultiplicationDefinable.factorialInProof_8 = @Corollaries.factorialInProof_8 := rfl

theorem corollariesInProof_102_agree : @BuchiMultiplicationDefinable.corollariesInProof_102 = @Corollaries.corollariesInProof_102 := rfl

theorem corollariesInProof_115_agree : @BuchiMultiplicationDefinable.corollariesInProof_115 = @Corollaries.corollariesInProof_115 := rfl

theorem corollariesInProof_155_agree : @BuchiMultiplicationDefinable.corollariesInProof_155 = @Corollaries.corollariesInProof_155 := rfl

theorem corollariesInProof_325_agree : @BuchiMultiplicationDefinable.corollariesInProof_325 = @Corollaries.corollariesInProof_325 := rfl

theorem corollariesInProof_191_agree : @BuchiMultiplicationDefinable.corollariesInProof_191 = @Corollaries.corollariesInProof_191 := rfl

theorem corollariesInProof_291_agree : @BuchiMultiplicationDefinable.corollariesInProof_291 = @Corollaries.corollariesInProof_291 := rfl

theorem corollariesInProof_95_agree : @BuchiMultiplicationDefinable.corollariesInProof_95 = @Corollaries.corollariesInProof_95 := rfl

theorem corollariesInProof_100_agree : @BuchiMultiplicationDefinable.corollariesInProof_100 = @Corollaries.corollariesInProof_100 := rfl

theorem descendedBlowupData_agree : @BuchiMultiplicationDefinable.descendedBlowupData = @Corollaries.descendedBlowupData := rfl

theorem maxDescendedBlowupData_2_agree : @BuchiMultiplicationDefinable.maxDescendedBlowupData_2 = @Corollaries.maxDescendedBlowupData_2 := by
  delta BuchiMultiplicationDefinable.maxDescendedBlowupData_2 Corollaries.maxDescendedBlowupData_2
  rfl

theorem maxDescendedBlowupData_agree : @BuchiMultiplicationDefinable.maxDescendedBlowupData = @Corollaries.maxDescendedBlowupData := by
  delta BuchiMultiplicationDefinable.maxDescendedBlowupData Corollaries.maxDescendedBlowupData
  rfl

theorem corollariesInProof_24_agree : @BuchiMultiplicationDefinable.corollariesInProof_24 = @Corollaries.corollariesInProof_24 := by
  delta BuchiMultiplicationDefinable.corollariesInProof_24 Corollaries.corollariesInProof_24
  rw [maxDescendedBlowupData_2_agree]

theorem corollariesInProof_27_agree : @BuchiMultiplicationDefinable.corollariesInProof_27 = @Corollaries.corollariesInProof_27 := by
  delta BuchiMultiplicationDefinable.corollariesInProof_27 Corollaries.corollariesInProof_27
  rw [maxDescendedBlowupData_agree]

theorem corollariesInProof_76_agree : @BuchiMultiplicationDefinable.corollariesInProof_76 = @Corollaries.corollariesInProof_76 := rfl

theorem boxSumStep_agree : @BuchiMultiplicationDefinable.boxSumStep = @Corollaries.EffectiveNumberFieldBounds.boxSumStep := rfl

theorem iterate99Pow_agree : @BuchiMultiplicationDefinable.iterate99Pow = @Corollaries.EffectiveNumberFieldBounds.iterate99Pow := rfl

theorem valueRunBound_agree : @BuchiMultiplicationDefinable.valueRunBound = @Corollaries.EffectiveNumberFieldBounds.valueRunBound := rfl

theorem polyValueAbcConstant_agree : @BuchiMultiplicationDefinable.polyValueAbcConstant = @Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant := by
  delta BuchiMultiplicationDefinable.polyValueAbcConstant Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant
  rw [corollariesInProof_76_agree, corollariesInProof_24_agree, corollariesInProof_27_agree,
    sharpConstant_agree]

theorem IsBuchiSequence_agree : @BuchiMultiplicationDefinable.IsBuchiSequence = @Corollaries.IsBuchiSequence := rfl

theorem BuchiDefinesProduct_agree : @BuchiMultiplicationDefinable.BuchiDefinesProduct = @Corollaries.BuchiDefinesProduct := rfl

theorem theoremProved : BuchiMultiplicationDefinable.Statement := by
  unfold BuchiMultiplicationDefinable.Statement
  rw [BuchiDefinesProduct_agree, valueRunBound_agree, polyValueAbcConstant_agree]
  exact Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.mul_buchiDefinable

end BuchiMultiplicationDefinableProof
