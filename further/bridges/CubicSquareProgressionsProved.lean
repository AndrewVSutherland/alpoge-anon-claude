import Statements.CubicSquareProgressions
import P.DiophantineApplications.ConsecutiveSquareValues.SquareValuesAndRationalDistances

namespace CubicSquareProgressionsProof

theorem tower_agree : @CubicSquareProgressions.tower = @AbcStatement.tower := by
  delta CubicSquareProgressions.tower AbcStatement.tower
  rfl

theorem sharpConstant_agree : @CubicSquareProgressions.sharpConstant = @Arithmetic.ExplicitConstantsForm.sharpConstant := by
  delta CubicSquareProgressions.sharpConstant Arithmetic.ExplicitConstantsForm.sharpConstant
  rw [tower_agree]

theorem corollariesInProof_165_agree : @CubicSquareProgressions.corollariesInProof_165 = @Corollaries.corollariesInProof_165 := rfl

theorem arithmeticAbelianHeights_7_agree : @CubicSquareProgressions.arithmeticAbelianHeights_7 = @Corollaries.arithmeticAbelianHeights_7 := rfl

theorem corollariesInProof_54_agree : @CubicSquareProgressions.corollariesInProof_54 = @Corollaries.corollariesInProof_54 := rfl

theorem corollariesInProof_176_agree : @CubicSquareProgressions.corollariesInProof_176 = @Corollaries.corollariesInProof_176 := rfl

theorem corollariesInProof_96_agree : @CubicSquareProgressions.corollariesInProof_96 = @Corollaries.corollariesInProof_96 := rfl

theorem corollariesInProof_250_agree : @CubicSquareProgressions.corollariesInProof_250 = @Corollaries.corollariesInProof_250 := rfl

theorem corollariesInProof_254_agree : @CubicSquareProgressions.corollariesInProof_254 = @Corollaries.corollariesInProof_254 := rfl

theorem corollariesInProof_91_agree : @CubicSquareProgressions.corollariesInProof_91 = @Corollaries.corollariesInProof_91 := rfl

theorem corollariesInProof_36_agree : @CubicSquareProgressions.corollariesInProof_36 = @Corollaries.corollariesInProof_36 := rfl

theorem factorialInProof_8_agree : @CubicSquareProgressions.factorialInProof_8 = @Corollaries.factorialInProof_8 := rfl

theorem corollariesInProof_102_agree : @CubicSquareProgressions.corollariesInProof_102 = @Corollaries.corollariesInProof_102 := rfl

theorem corollariesInProof_115_agree : @CubicSquareProgressions.corollariesInProof_115 = @Corollaries.corollariesInProof_115 := rfl

theorem corollariesInProof_155_agree : @CubicSquareProgressions.corollariesInProof_155 = @Corollaries.corollariesInProof_155 := rfl

theorem corollariesInProof_325_agree : @CubicSquareProgressions.corollariesInProof_325 = @Corollaries.corollariesInProof_325 := rfl

theorem corollariesInProof_191_agree : @CubicSquareProgressions.corollariesInProof_191 = @Corollaries.corollariesInProof_191 := rfl

theorem corollariesInProof_291_agree : @CubicSquareProgressions.corollariesInProof_291 = @Corollaries.corollariesInProof_291 := rfl

theorem corollariesInProof_95_agree : @CubicSquareProgressions.corollariesInProof_95 = @Corollaries.corollariesInProof_95 := rfl

theorem corollariesInProof_100_agree : @CubicSquareProgressions.corollariesInProof_100 = @Corollaries.corollariesInProof_100 := rfl

theorem descendedBlowupData_agree : @CubicSquareProgressions.descendedBlowupData = @Corollaries.descendedBlowupData := rfl

theorem maxDescendedBlowupData_2_agree : @CubicSquareProgressions.maxDescendedBlowupData_2 = @Corollaries.maxDescendedBlowupData_2 := by
  delta CubicSquareProgressions.maxDescendedBlowupData_2 Corollaries.maxDescendedBlowupData_2
  rfl

theorem maxDescendedBlowupData_agree : @CubicSquareProgressions.maxDescendedBlowupData = @Corollaries.maxDescendedBlowupData := by
  delta CubicSquareProgressions.maxDescendedBlowupData Corollaries.maxDescendedBlowupData
  rfl

theorem corollariesInProof_24_agree : @CubicSquareProgressions.corollariesInProof_24 = @Corollaries.corollariesInProof_24 := by
  delta CubicSquareProgressions.corollariesInProof_24 Corollaries.corollariesInProof_24
  rw [maxDescendedBlowupData_2_agree]

theorem corollariesInProof_27_agree : @CubicSquareProgressions.corollariesInProof_27 = @Corollaries.corollariesInProof_27 := by
  delta CubicSquareProgressions.corollariesInProof_27 Corollaries.corollariesInProof_27
  rw [maxDescendedBlowupData_agree]

theorem corollariesInProof_76_agree : @CubicSquareProgressions.corollariesInProof_76 = @Corollaries.corollariesInProof_76 := rfl

theorem boxSumStep_agree : @CubicSquareProgressions.boxSumStep = @Corollaries.EffectiveNumberFieldBounds.boxSumStep := rfl

theorem iterate99Pow_agree : @CubicSquareProgressions.iterate99Pow = @Corollaries.EffectiveNumberFieldBounds.iterate99Pow := rfl

theorem valueRunBound_agree : @CubicSquareProgressions.valueRunBound = @Corollaries.EffectiveNumberFieldBounds.valueRunBound := rfl

theorem polyValueAbcConstant_agree : @CubicSquareProgressions.polyValueAbcConstant = @Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant := by
  delta CubicSquareProgressions.polyValueAbcConstant Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant
  rw [corollariesInProof_76_agree, corollariesInProof_24_agree, corollariesInProof_27_agree,
    sharpConstant_agree]

theorem CubicSquareProgressionBound_agree : @CubicSquareProgressions.CubicSquareProgressionBound = @Corollaries.EffectiveNumberFieldBounds.CubicSquareProgressionBound := rfl

theorem theoremProved : CubicSquareProgressions.Statement := by
  unfold CubicSquareProgressions.Statement
  rw [CubicSquareProgressionBound_agree, valueRunBound_agree, polyValueAbcConstant_agree]
  exact Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.separableCubic_noSquareProgression

end CubicSquareProgressionsProof
