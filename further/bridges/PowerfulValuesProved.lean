import Statements.PowerfulValues
import P.DiophantineApplications.ConsecutiveSquareValues.SquareValuesAndRationalDistances

namespace PowerfulValuesProof

theorem tower_agree : @PowerfulValues.tower = @AbcStatement.tower := by
  delta PowerfulValues.tower AbcStatement.tower
  rfl

theorem sharpConstant_agree : @PowerfulValues.sharpConstant = @Arithmetic.ExplicitConstantsForm.sharpConstant := by
  delta PowerfulValues.sharpConstant Arithmetic.ExplicitConstantsForm.sharpConstant
  rw [tower_agree]

theorem corollariesInProof_165_agree : @PowerfulValues.corollariesInProof_165 = @Corollaries.corollariesInProof_165 := rfl

theorem arithmeticAbelianHeights_7_agree : @PowerfulValues.arithmeticAbelianHeights_7 = @Corollaries.arithmeticAbelianHeights_7 := rfl

theorem corollariesInProof_54_agree : @PowerfulValues.corollariesInProof_54 = @Corollaries.corollariesInProof_54 := rfl

theorem corollariesInProof_176_agree : @PowerfulValues.corollariesInProof_176 = @Corollaries.corollariesInProof_176 := rfl

theorem corollariesInProof_96_agree : @PowerfulValues.corollariesInProof_96 = @Corollaries.corollariesInProof_96 := rfl

theorem corollariesInProof_250_agree : @PowerfulValues.corollariesInProof_250 = @Corollaries.corollariesInProof_250 := rfl

theorem corollariesInProof_254_agree : @PowerfulValues.corollariesInProof_254 = @Corollaries.corollariesInProof_254 := rfl

theorem corollariesInProof_91_agree : @PowerfulValues.corollariesInProof_91 = @Corollaries.corollariesInProof_91 := rfl

theorem corollariesInProof_36_agree : @PowerfulValues.corollariesInProof_36 = @Corollaries.corollariesInProof_36 := rfl

theorem factorialInProof_8_agree : @PowerfulValues.factorialInProof_8 = @Corollaries.factorialInProof_8 := rfl

theorem corollariesInProof_102_agree : @PowerfulValues.corollariesInProof_102 = @Corollaries.corollariesInProof_102 := rfl

theorem corollariesInProof_115_agree : @PowerfulValues.corollariesInProof_115 = @Corollaries.corollariesInProof_115 := rfl

theorem corollariesInProof_155_agree : @PowerfulValues.corollariesInProof_155 = @Corollaries.corollariesInProof_155 := rfl

theorem corollariesInProof_325_agree : @PowerfulValues.corollariesInProof_325 = @Corollaries.corollariesInProof_325 := rfl

theorem corollariesInProof_191_agree : @PowerfulValues.corollariesInProof_191 = @Corollaries.corollariesInProof_191 := rfl

theorem corollariesInProof_291_agree : @PowerfulValues.corollariesInProof_291 = @Corollaries.corollariesInProof_291 := rfl

theorem corollariesInProof_95_agree : @PowerfulValues.corollariesInProof_95 = @Corollaries.corollariesInProof_95 := rfl

theorem corollariesInProof_100_agree : @PowerfulValues.corollariesInProof_100 = @Corollaries.corollariesInProof_100 := rfl

theorem descendedBlowupData_agree : @PowerfulValues.descendedBlowupData = @Corollaries.descendedBlowupData := rfl

theorem maxDescendedBlowupData_2_agree : @PowerfulValues.maxDescendedBlowupData_2 = @Corollaries.maxDescendedBlowupData_2 := by
  delta PowerfulValues.maxDescendedBlowupData_2 Corollaries.maxDescendedBlowupData_2
  rfl

theorem maxDescendedBlowupData_agree : @PowerfulValues.maxDescendedBlowupData = @Corollaries.maxDescendedBlowupData := by
  delta PowerfulValues.maxDescendedBlowupData Corollaries.maxDescendedBlowupData
  rfl

theorem corollariesInProof_24_agree : @PowerfulValues.corollariesInProof_24 = @Corollaries.corollariesInProof_24 := by
  delta PowerfulValues.corollariesInProof_24 Corollaries.corollariesInProof_24
  rw [maxDescendedBlowupData_2_agree]

theorem corollariesInProof_27_agree : @PowerfulValues.corollariesInProof_27 = @Corollaries.corollariesInProof_27 := by
  delta PowerfulValues.corollariesInProof_27 Corollaries.corollariesInProof_27
  rw [maxDescendedBlowupData_agree]

theorem corollariesInProof_76_agree : @PowerfulValues.corollariesInProof_76 = @Corollaries.corollariesInProof_76 := rfl

theorem boxSumStep_agree : @PowerfulValues.boxSumStep = @Corollaries.EffectiveNumberFieldBounds.boxSumStep := rfl

theorem iterate99Pow_agree : @PowerfulValues.iterate99Pow = @Corollaries.EffectiveNumberFieldBounds.iterate99Pow := rfl

theorem valueRunBound_agree : @PowerfulValues.valueRunBound = @Corollaries.EffectiveNumberFieldBounds.valueRunBound := rfl

theorem polyValueAbcConstant_agree : @PowerfulValues.polyValueAbcConstant = @Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant := by
  delta PowerfulValues.polyValueAbcConstant Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant
  rw [corollariesInProof_76_agree, corollariesInProof_24_agree, corollariesInProof_27_agree,
    sharpConstant_agree]

theorem IsPowerful_agree : @PowerfulValues.IsPowerful = @Corollaries.IsPowerful := rfl

theorem MonicPowerfulValuesBound_agree : @PowerfulValues.MonicPowerfulValuesBound = @Corollaries.EffectiveNumberFieldBounds.MonicPowerfulValuesBound := rfl

theorem theoremProved : PowerfulValues.Statement := by
  unfold PowerfulValues.Statement
  rw [MonicPowerfulValuesBound_agree, valueRunBound_agree, polyValueAbcConstant_agree]
  exact Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.monicSeparable_not_allPowerfulValues

end PowerfulValuesProof
