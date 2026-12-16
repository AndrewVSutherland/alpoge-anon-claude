import Statements.SquareValues
import P.DiophantineApplications.ConsecutiveSquareValues.SquareValuesAndRationalDistances

namespace SquareValuesProof

theorem tower_agree : @SquareValues.tower = @AbcStatement.tower := by
  delta SquareValues.tower AbcStatement.tower
  rfl

theorem sharpConstant_agree : @SquareValues.sharpConstant = @Arithmetic.ExplicitConstantsForm.sharpConstant := by
  delta SquareValues.sharpConstant Arithmetic.ExplicitConstantsForm.sharpConstant
  rw [tower_agree]

theorem corollariesInProof_165_agree : @SquareValues.corollariesInProof_165 = @Corollaries.corollariesInProof_165 := rfl

theorem arithmeticAbelianHeights_7_agree : @SquareValues.arithmeticAbelianHeights_7 = @Corollaries.arithmeticAbelianHeights_7 := rfl

theorem corollariesInProof_54_agree : @SquareValues.corollariesInProof_54 = @Corollaries.corollariesInProof_54 := rfl

theorem corollariesInProof_176_agree : @SquareValues.corollariesInProof_176 = @Corollaries.corollariesInProof_176 := rfl

theorem corollariesInProof_96_agree : @SquareValues.corollariesInProof_96 = @Corollaries.corollariesInProof_96 := rfl

theorem corollariesInProof_250_agree : @SquareValues.corollariesInProof_250 = @Corollaries.corollariesInProof_250 := rfl

theorem corollariesInProof_254_agree : @SquareValues.corollariesInProof_254 = @Corollaries.corollariesInProof_254 := rfl

theorem corollariesInProof_91_agree : @SquareValues.corollariesInProof_91 = @Corollaries.corollariesInProof_91 := rfl

theorem corollariesInProof_36_agree : @SquareValues.corollariesInProof_36 = @Corollaries.corollariesInProof_36 := rfl

theorem factorialInProof_8_agree : @SquareValues.factorialInProof_8 = @Corollaries.factorialInProof_8 := rfl

theorem corollariesInProof_102_agree : @SquareValues.corollariesInProof_102 = @Corollaries.corollariesInProof_102 := rfl

theorem corollariesInProof_115_agree : @SquareValues.corollariesInProof_115 = @Corollaries.corollariesInProof_115 := rfl

theorem corollariesInProof_155_agree : @SquareValues.corollariesInProof_155 = @Corollaries.corollariesInProof_155 := rfl

theorem corollariesInProof_325_agree : @SquareValues.corollariesInProof_325 = @Corollaries.corollariesInProof_325 := rfl

theorem corollariesInProof_191_agree : @SquareValues.corollariesInProof_191 = @Corollaries.corollariesInProof_191 := rfl

theorem corollariesInProof_291_agree : @SquareValues.corollariesInProof_291 = @Corollaries.corollariesInProof_291 := rfl

theorem corollariesInProof_95_agree : @SquareValues.corollariesInProof_95 = @Corollaries.corollariesInProof_95 := rfl

theorem corollariesInProof_100_agree : @SquareValues.corollariesInProof_100 = @Corollaries.corollariesInProof_100 := rfl

theorem descendedBlowupData_agree : @SquareValues.descendedBlowupData = @Corollaries.descendedBlowupData := rfl

theorem maxDescendedBlowupData_2_agree : @SquareValues.maxDescendedBlowupData_2 = @Corollaries.maxDescendedBlowupData_2 := by
  delta SquareValues.maxDescendedBlowupData_2 Corollaries.maxDescendedBlowupData_2
  rfl

theorem maxDescendedBlowupData_agree : @SquareValues.maxDescendedBlowupData = @Corollaries.maxDescendedBlowupData := by
  delta SquareValues.maxDescendedBlowupData Corollaries.maxDescendedBlowupData
  rfl

theorem corollariesInProof_24_agree : @SquareValues.corollariesInProof_24 = @Corollaries.corollariesInProof_24 := by
  delta SquareValues.corollariesInProof_24 Corollaries.corollariesInProof_24
  rw [maxDescendedBlowupData_2_agree]

theorem corollariesInProof_27_agree : @SquareValues.corollariesInProof_27 = @Corollaries.corollariesInProof_27 := by
  delta SquareValues.corollariesInProof_27 Corollaries.corollariesInProof_27
  rw [maxDescendedBlowupData_agree]

theorem corollariesInProof_76_agree : @SquareValues.corollariesInProof_76 = @Corollaries.corollariesInProof_76 := rfl

theorem boxSumStep_agree : @SquareValues.boxSumStep = @Corollaries.EffectiveNumberFieldBounds.boxSumStep := rfl

theorem iterate99Pow_agree : @SquareValues.iterate99Pow = @Corollaries.EffectiveNumberFieldBounds.iterate99Pow := rfl

theorem valueRunBound_agree : @SquareValues.valueRunBound = @Corollaries.EffectiveNumberFieldBounds.valueRunBound := rfl

theorem polyValueAbcConstant_agree : @SquareValues.polyValueAbcConstant = @Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant := by
  delta SquareValues.polyValueAbcConstant Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant
  rw [corollariesInProof_76_agree, corollariesInProof_24_agree, corollariesInProof_27_agree,
    sharpConstant_agree]

theorem SquareValuesBound_agree : @SquareValues.SquareValuesBound = @Corollaries.EffectiveNumberFieldBounds.SquareValuesBound := rfl

theorem theoremProved : SquareValues.Statement := by
  unfold SquareValues.Statement
  rw [SquareValuesBound_agree, valueRunBound_agree, polyValueAbcConstant_agree]
  exact Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.isSquare_of_squareValues

end SquareValuesProof
