import Statements.MonicPowerValues
import P.DiophantineApplications.ConsecutiveSquareValues.SquareValuesAndRationalDistances

namespace MonicPowerValuesProof

theorem tower_agree : @MonicPowerValues.tower = @AbcStatement.tower := by
  delta MonicPowerValues.tower AbcStatement.tower
  rfl

theorem sharpConstant_agree : @MonicPowerValues.sharpConstant = @Arithmetic.ExplicitConstantsForm.sharpConstant := by
  delta MonicPowerValues.sharpConstant Arithmetic.ExplicitConstantsForm.sharpConstant
  rw [tower_agree]

theorem corollariesInProof_165_agree : @MonicPowerValues.corollariesInProof_165 = @Corollaries.corollariesInProof_165 := rfl

theorem arithmeticAbelianHeights_7_agree : @MonicPowerValues.arithmeticAbelianHeights_7 = @Corollaries.arithmeticAbelianHeights_7 := rfl

theorem corollariesInProof_54_agree : @MonicPowerValues.corollariesInProof_54 = @Corollaries.corollariesInProof_54 := rfl

theorem corollariesInProof_176_agree : @MonicPowerValues.corollariesInProof_176 = @Corollaries.corollariesInProof_176 := rfl

theorem corollariesInProof_96_agree : @MonicPowerValues.corollariesInProof_96 = @Corollaries.corollariesInProof_96 := rfl

theorem corollariesInProof_250_agree : @MonicPowerValues.corollariesInProof_250 = @Corollaries.corollariesInProof_250 := rfl

theorem corollariesInProof_254_agree : @MonicPowerValues.corollariesInProof_254 = @Corollaries.corollariesInProof_254 := rfl

theorem corollariesInProof_91_agree : @MonicPowerValues.corollariesInProof_91 = @Corollaries.corollariesInProof_91 := rfl

theorem corollariesInProof_36_agree : @MonicPowerValues.corollariesInProof_36 = @Corollaries.corollariesInProof_36 := rfl

theorem factorialInProof_8_agree : @MonicPowerValues.factorialInProof_8 = @Corollaries.factorialInProof_8 := rfl

theorem corollariesInProof_102_agree : @MonicPowerValues.corollariesInProof_102 = @Corollaries.corollariesInProof_102 := rfl

theorem corollariesInProof_115_agree : @MonicPowerValues.corollariesInProof_115 = @Corollaries.corollariesInProof_115 := rfl

theorem corollariesInProof_155_agree : @MonicPowerValues.corollariesInProof_155 = @Corollaries.corollariesInProof_155 := rfl

theorem corollariesInProof_325_agree : @MonicPowerValues.corollariesInProof_325 = @Corollaries.corollariesInProof_325 := rfl

theorem corollariesInProof_191_agree : @MonicPowerValues.corollariesInProof_191 = @Corollaries.corollariesInProof_191 := rfl

theorem corollariesInProof_291_agree : @MonicPowerValues.corollariesInProof_291 = @Corollaries.corollariesInProof_291 := rfl

theorem corollariesInProof_95_agree : @MonicPowerValues.corollariesInProof_95 = @Corollaries.corollariesInProof_95 := rfl

theorem corollariesInProof_100_agree : @MonicPowerValues.corollariesInProof_100 = @Corollaries.corollariesInProof_100 := rfl

theorem descendedBlowupData_agree : @MonicPowerValues.descendedBlowupData = @Corollaries.descendedBlowupData := rfl

theorem maxDescendedBlowupData_2_agree : @MonicPowerValues.maxDescendedBlowupData_2 = @Corollaries.maxDescendedBlowupData_2 := by
  delta MonicPowerValues.maxDescendedBlowupData_2 Corollaries.maxDescendedBlowupData_2
  rfl

theorem maxDescendedBlowupData_agree : @MonicPowerValues.maxDescendedBlowupData = @Corollaries.maxDescendedBlowupData := by
  delta MonicPowerValues.maxDescendedBlowupData Corollaries.maxDescendedBlowupData
  rfl

theorem corollariesInProof_24_agree : @MonicPowerValues.corollariesInProof_24 = @Corollaries.corollariesInProof_24 := by
  delta MonicPowerValues.corollariesInProof_24 Corollaries.corollariesInProof_24
  rw [maxDescendedBlowupData_2_agree]

theorem corollariesInProof_27_agree : @MonicPowerValues.corollariesInProof_27 = @Corollaries.corollariesInProof_27 := by
  delta MonicPowerValues.corollariesInProof_27 Corollaries.corollariesInProof_27
  rw [maxDescendedBlowupData_agree]

theorem corollariesInProof_76_agree : @MonicPowerValues.corollariesInProof_76 = @Corollaries.corollariesInProof_76 := rfl

theorem boxSumStep_agree : @MonicPowerValues.boxSumStep = @Corollaries.EffectiveNumberFieldBounds.boxSumStep := rfl

theorem iterate99Pow_agree : @MonicPowerValues.iterate99Pow = @Corollaries.EffectiveNumberFieldBounds.iterate99Pow := rfl

theorem valueRunBound_agree : @MonicPowerValues.valueRunBound = @Corollaries.EffectiveNumberFieldBounds.valueRunBound := rfl

theorem polyValueAbcConstant_agree : @MonicPowerValues.polyValueAbcConstant = @Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant := by
  delta MonicPowerValues.polyValueAbcConstant Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant
  rw [corollariesInProof_76_agree, corollariesInProof_24_agree, corollariesInProof_27_agree,
    sharpConstant_agree]

theorem MonicPowerValuesBound_agree : @MonicPowerValues.MonicPowerValuesBound = @Corollaries.EffectiveNumberFieldBounds.MonicPowerValuesBound := rfl

theorem theoremProved : MonicPowerValues.Statement := by
  unfold MonicPowerValues.Statement
  rw [MonicPowerValuesBound_agree, valueRunBound_agree, polyValueAbcConstant_agree]
  exact Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.eq_X_add_C_pow_of_rthPowerValues

end MonicPowerValuesProof
