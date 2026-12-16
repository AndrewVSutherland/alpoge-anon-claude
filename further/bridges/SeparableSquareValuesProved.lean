import Statements.SeparableSquareValues
import P.DiophantineApplications.ConsecutiveSquareValues.SquareValuesAndRationalDistances

namespace SeparableSquareValuesProof

theorem tower_agree : @SeparableSquareValues.tower = @AbcStatement.tower := by
  delta SeparableSquareValues.tower AbcStatement.tower
  rfl

theorem sharpConstant_agree : @SeparableSquareValues.sharpConstant = @Arithmetic.ExplicitConstantsForm.sharpConstant := by
  delta SeparableSquareValues.sharpConstant Arithmetic.ExplicitConstantsForm.sharpConstant
  rw [tower_agree]

theorem corollariesInProof_165_agree : @SeparableSquareValues.corollariesInProof_165 = @Corollaries.corollariesInProof_165 := rfl

theorem arithmeticAbelianHeights_7_agree : @SeparableSquareValues.arithmeticAbelianHeights_7 = @Corollaries.arithmeticAbelianHeights_7 := rfl

theorem corollariesInProof_54_agree : @SeparableSquareValues.corollariesInProof_54 = @Corollaries.corollariesInProof_54 := rfl

theorem corollariesInProof_176_agree : @SeparableSquareValues.corollariesInProof_176 = @Corollaries.corollariesInProof_176 := rfl

theorem corollariesInProof_96_agree : @SeparableSquareValues.corollariesInProof_96 = @Corollaries.corollariesInProof_96 := rfl

theorem corollariesInProof_250_agree : @SeparableSquareValues.corollariesInProof_250 = @Corollaries.corollariesInProof_250 := rfl

theorem corollariesInProof_254_agree : @SeparableSquareValues.corollariesInProof_254 = @Corollaries.corollariesInProof_254 := rfl

theorem corollariesInProof_91_agree : @SeparableSquareValues.corollariesInProof_91 = @Corollaries.corollariesInProof_91 := rfl

theorem corollariesInProof_36_agree : @SeparableSquareValues.corollariesInProof_36 = @Corollaries.corollariesInProof_36 := rfl

theorem factorialInProof_8_agree : @SeparableSquareValues.factorialInProof_8 = @Corollaries.factorialInProof_8 := rfl

theorem corollariesInProof_102_agree : @SeparableSquareValues.corollariesInProof_102 = @Corollaries.corollariesInProof_102 := rfl

theorem corollariesInProof_115_agree : @SeparableSquareValues.corollariesInProof_115 = @Corollaries.corollariesInProof_115 := rfl

theorem corollariesInProof_155_agree : @SeparableSquareValues.corollariesInProof_155 = @Corollaries.corollariesInProof_155 := rfl

theorem corollariesInProof_325_agree : @SeparableSquareValues.corollariesInProof_325 = @Corollaries.corollariesInProof_325 := rfl

theorem corollariesInProof_191_agree : @SeparableSquareValues.corollariesInProof_191 = @Corollaries.corollariesInProof_191 := rfl

theorem corollariesInProof_291_agree : @SeparableSquareValues.corollariesInProof_291 = @Corollaries.corollariesInProof_291 := rfl

theorem corollariesInProof_95_agree : @SeparableSquareValues.corollariesInProof_95 = @Corollaries.corollariesInProof_95 := rfl

theorem corollariesInProof_100_agree : @SeparableSquareValues.corollariesInProof_100 = @Corollaries.corollariesInProof_100 := rfl

theorem descendedBlowupData_agree : @SeparableSquareValues.descendedBlowupData = @Corollaries.descendedBlowupData := rfl

theorem maxDescendedBlowupData_2_agree : @SeparableSquareValues.maxDescendedBlowupData_2 = @Corollaries.maxDescendedBlowupData_2 := by
  delta SeparableSquareValues.maxDescendedBlowupData_2 Corollaries.maxDescendedBlowupData_2
  rfl

theorem maxDescendedBlowupData_agree : @SeparableSquareValues.maxDescendedBlowupData = @Corollaries.maxDescendedBlowupData := by
  delta SeparableSquareValues.maxDescendedBlowupData Corollaries.maxDescendedBlowupData
  rfl

theorem corollariesInProof_24_agree : @SeparableSquareValues.corollariesInProof_24 = @Corollaries.corollariesInProof_24 := by
  delta SeparableSquareValues.corollariesInProof_24 Corollaries.corollariesInProof_24
  rw [maxDescendedBlowupData_2_agree]

theorem corollariesInProof_27_agree : @SeparableSquareValues.corollariesInProof_27 = @Corollaries.corollariesInProof_27 := by
  delta SeparableSquareValues.corollariesInProof_27 Corollaries.corollariesInProof_27
  rw [maxDescendedBlowupData_agree]

theorem corollariesInProof_76_agree : @SeparableSquareValues.corollariesInProof_76 = @Corollaries.corollariesInProof_76 := rfl

theorem boxSumStep_agree : @SeparableSquareValues.boxSumStep = @Corollaries.EffectiveNumberFieldBounds.boxSumStep := rfl

theorem iterate99Pow_agree : @SeparableSquareValues.iterate99Pow = @Corollaries.EffectiveNumberFieldBounds.iterate99Pow := rfl

theorem valueRunBound_agree : @SeparableSquareValues.valueRunBound = @Corollaries.EffectiveNumberFieldBounds.valueRunBound := rfl

theorem polyValueAbcConstant_agree : @SeparableSquareValues.polyValueAbcConstant = @Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant := by
  delta SeparableSquareValues.polyValueAbcConstant Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant
  rw [corollariesInProof_76_agree, corollariesInProof_24_agree, corollariesInProof_27_agree,
    sharpConstant_agree]

theorem SeparableSquareValuesBound_agree : @SeparableSquareValues.SeparableSquareValuesBound = @Corollaries.EffectiveNumberFieldBounds.SeparableSquareValuesBound := rfl

theorem theoremProved : SeparableSquareValues.Statement := by
  unfold SeparableSquareValues.Statement
  rw [SeparableSquareValuesBound_agree, valueRunBound_agree, polyValueAbcConstant_agree]
  exact Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.separable_not_allSquareValues

end SeparableSquareValuesProof
