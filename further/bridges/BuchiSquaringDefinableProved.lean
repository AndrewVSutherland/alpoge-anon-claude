import Statements.BuchiSquaringDefinable
import P.DiophantineApplications.ExplicitConsequences.MultiplesSquaresAndPowers

namespace BuchiSquaringDefinableProof

theorem tower_agree : @BuchiSquaringDefinable.tower = @AbcStatement.tower := by
  delta BuchiSquaringDefinable.tower AbcStatement.tower
  rfl

theorem sharpConstant_agree : @BuchiSquaringDefinable.sharpConstant = @Arithmetic.ExplicitConstantsForm.sharpConstant := by
  delta BuchiSquaringDefinable.sharpConstant Arithmetic.ExplicitConstantsForm.sharpConstant
  rw [tower_agree]

theorem corollariesInProof_165_agree : @BuchiSquaringDefinable.corollariesInProof_165 = @Corollaries.corollariesInProof_165 := rfl

theorem arithmeticAbelianHeights_7_agree : @BuchiSquaringDefinable.arithmeticAbelianHeights_7 = @Corollaries.arithmeticAbelianHeights_7 := rfl

theorem corollariesInProof_54_agree : @BuchiSquaringDefinable.corollariesInProof_54 = @Corollaries.corollariesInProof_54 := rfl

theorem corollariesInProof_176_agree : @BuchiSquaringDefinable.corollariesInProof_176 = @Corollaries.corollariesInProof_176 := rfl

theorem corollariesInProof_96_agree : @BuchiSquaringDefinable.corollariesInProof_96 = @Corollaries.corollariesInProof_96 := rfl

theorem corollariesInProof_250_agree : @BuchiSquaringDefinable.corollariesInProof_250 = @Corollaries.corollariesInProof_250 := rfl

theorem corollariesInProof_254_agree : @BuchiSquaringDefinable.corollariesInProof_254 = @Corollaries.corollariesInProof_254 := rfl

theorem corollariesInProof_91_agree : @BuchiSquaringDefinable.corollariesInProof_91 = @Corollaries.corollariesInProof_91 := rfl

theorem corollariesInProof_36_agree : @BuchiSquaringDefinable.corollariesInProof_36 = @Corollaries.corollariesInProof_36 := rfl

theorem factorialInProof_8_agree : @BuchiSquaringDefinable.factorialInProof_8 = @Corollaries.factorialInProof_8 := rfl

theorem corollariesInProof_102_agree : @BuchiSquaringDefinable.corollariesInProof_102 = @Corollaries.corollariesInProof_102 := rfl

theorem corollariesInProof_115_agree : @BuchiSquaringDefinable.corollariesInProof_115 = @Corollaries.corollariesInProof_115 := rfl

theorem corollariesInProof_155_agree : @BuchiSquaringDefinable.corollariesInProof_155 = @Corollaries.corollariesInProof_155 := rfl

theorem corollariesInProof_325_agree : @BuchiSquaringDefinable.corollariesInProof_325 = @Corollaries.corollariesInProof_325 := rfl

theorem corollariesInProof_191_agree : @BuchiSquaringDefinable.corollariesInProof_191 = @Corollaries.corollariesInProof_191 := rfl

theorem corollariesInProof_291_agree : @BuchiSquaringDefinable.corollariesInProof_291 = @Corollaries.corollariesInProof_291 := rfl

theorem corollariesInProof_95_agree : @BuchiSquaringDefinable.corollariesInProof_95 = @Corollaries.corollariesInProof_95 := rfl

theorem corollariesInProof_100_agree : @BuchiSquaringDefinable.corollariesInProof_100 = @Corollaries.corollariesInProof_100 := rfl

theorem descendedBlowupData_agree : @BuchiSquaringDefinable.descendedBlowupData = @Corollaries.descendedBlowupData := rfl

theorem maxDescendedBlowupData_2_agree : @BuchiSquaringDefinable.maxDescendedBlowupData_2 = @Corollaries.maxDescendedBlowupData_2 := by
  delta BuchiSquaringDefinable.maxDescendedBlowupData_2 Corollaries.maxDescendedBlowupData_2
  rfl

theorem maxDescendedBlowupData_agree : @BuchiSquaringDefinable.maxDescendedBlowupData = @Corollaries.maxDescendedBlowupData := by
  delta BuchiSquaringDefinable.maxDescendedBlowupData Corollaries.maxDescendedBlowupData
  rfl

theorem corollariesInProof_24_agree : @BuchiSquaringDefinable.corollariesInProof_24 = @Corollaries.corollariesInProof_24 := by
  delta BuchiSquaringDefinable.corollariesInProof_24 Corollaries.corollariesInProof_24
  rw [maxDescendedBlowupData_2_agree]

theorem corollariesInProof_27_agree : @BuchiSquaringDefinable.corollariesInProof_27 = @Corollaries.corollariesInProof_27 := by
  delta BuchiSquaringDefinable.corollariesInProof_27 Corollaries.corollariesInProof_27
  rw [maxDescendedBlowupData_agree]

theorem corollariesInProof_76_agree : @BuchiSquaringDefinable.corollariesInProof_76 = @Corollaries.corollariesInProof_76 := rfl

theorem boxSumStep_agree : @BuchiSquaringDefinable.boxSumStep = @Corollaries.EffectiveNumberFieldBounds.boxSumStep := rfl

theorem iterate99Pow_agree : @BuchiSquaringDefinable.iterate99Pow = @Corollaries.EffectiveNumberFieldBounds.iterate99Pow := rfl

theorem valueRunBound_agree : @BuchiSquaringDefinable.valueRunBound = @Corollaries.EffectiveNumberFieldBounds.valueRunBound := rfl

theorem polyValueAbcConstant_agree : @BuchiSquaringDefinable.polyValueAbcConstant = @Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant := by
  delta BuchiSquaringDefinable.polyValueAbcConstant Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.polyValueAbcConstant
  rw [corollariesInProof_76_agree, corollariesInProof_24_agree, corollariesInProof_27_agree,
    sharpConstant_agree]

theorem IsBuchiSequence_agree : @BuchiSquaringDefinable.IsBuchiSequence = @Corollaries.IsBuchiSequence := rfl

theorem BuchiDefinesSquaring_agree : @BuchiSquaringDefinable.BuchiDefinesSquaring = @Corollaries.BuchiDefinesSquaring := rfl

theorem theoremProved : BuchiSquaringDefinable.Statement := by
  unfold BuchiSquaringDefinable.Statement
  rw [BuchiDefinesSquaring_agree, valueRunBound_agree, polyValueAbcConstant_agree]
  exact Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.squaring_buchiDefinable

end BuchiSquaringDefinableProof
