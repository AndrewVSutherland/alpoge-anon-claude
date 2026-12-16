import Statements.PowerFreeValuesBoxes
import P.DiophantineApplications.PowerFreeValueDensities.ShortBoxDensity

namespace PowerFreeValuesBoxesProof

theorem tower_agree : @PowerFreeValuesBoxes.tower = @AbcStatement.tower := by
  delta PowerFreeValuesBoxes.tower AbcStatement.tower
  rfl

theorem sharpConstant_agree :
    @PowerFreeValuesBoxes.sharpConstant = @Arithmetic.ExplicitConstantsForm.sharpConstant := by
  funext d n
  unfold PowerFreeValuesBoxes.sharpConstant Arithmetic.ExplicitConstantsForm.sharpConstant
  rw [tower_agree]

theorem arithmeticAbelianHeights_7_agree :
    @PowerFreeValuesBoxes.arithmeticAbelianHeights_7 =
      @Corollaries.arithmeticAbelianHeights_7 := rfl

theorem corollariesInProof_176_agree :
    @PowerFreeValuesBoxes.corollariesInProof_176 =
      @Corollaries.corollariesInProof_176 := rfl

theorem corollariesInProof_155_agree :
    @PowerFreeValuesBoxes.corollariesInProof_155 =
      @Corollaries.corollariesInProof_155 := rfl

theorem corollariesInProof_165_agree :
    @PowerFreeValuesBoxes.corollariesInProof_165 =
      @Corollaries.corollariesInProof_165 := rfl

theorem corollariesInProof_96_agree :
    @PowerFreeValuesBoxes.corollariesInProof_96 =
      @Corollaries.corollariesInProof_96 := rfl

theorem corollariesInProof_54_agree :
    @PowerFreeValuesBoxes.corollariesInProof_54 =
      @Corollaries.corollariesInProof_54 := rfl

theorem corollariesInProof_115_agree :
    @PowerFreeValuesBoxes.corollariesInProof_115 =
      @Corollaries.corollariesInProof_115 := rfl

theorem corollariesInProof_325_agree :
    @PowerFreeValuesBoxes.corollariesInProof_325 =
      @Corollaries.corollariesInProof_325 := rfl

theorem corollariesInProof_191_agree :
    @PowerFreeValuesBoxes.corollariesInProof_191 =
      @Corollaries.corollariesInProof_191 := rfl

theorem corollariesInProof_291_agree :
    @PowerFreeValuesBoxes.corollariesInProof_291 =
      @Corollaries.corollariesInProof_291 := rfl

theorem corollariesInProof_95_agree :
    @PowerFreeValuesBoxes.corollariesInProof_95 =
      @Corollaries.corollariesInProof_95 := rfl

theorem corollariesInProof_100_agree :
    @PowerFreeValuesBoxes.corollariesInProof_100 =
      @Corollaries.corollariesInProof_100 := rfl

theorem corollariesInProof_102_agree :
    @PowerFreeValuesBoxes.corollariesInProof_102 =
      @Corollaries.corollariesInProof_102 := rfl

theorem corollariesInProof_250_agree :
    @PowerFreeValuesBoxes.corollariesInProof_250 =
      @Corollaries.corollariesInProof_250 := rfl

theorem corollariesInProof_254_agree :
    @PowerFreeValuesBoxes.corollariesInProof_254 =
      @Corollaries.corollariesInProof_254 := rfl

theorem corollariesInProof_91_agree :
    @PowerFreeValuesBoxes.corollariesInProof_91 =
      @Corollaries.corollariesInProof_91 := rfl

theorem corollariesInProof_36_agree :
    @PowerFreeValuesBoxes.corollariesInProof_36 =
      @Corollaries.corollariesInProof_36 := rfl

theorem factorialInProof_8_agree :
    @PowerFreeValuesBoxes.factorialInProof_8 =
      @Corollaries.factorialInProof_8 := rfl

theorem descendedBlowupData_agree :
    @PowerFreeValuesBoxes.descendedBlowupData =
      @Corollaries.descendedBlowupData := rfl

theorem maxDescendedBlowupData_2_agree :
    @PowerFreeValuesBoxes.maxDescendedBlowupData_2 =
      @Corollaries.maxDescendedBlowupData_2 := by
  delta PowerFreeValuesBoxes.maxDescendedBlowupData_2 Corollaries.maxDescendedBlowupData_2
  rfl

theorem maxDescendedBlowupData_agree :
    @PowerFreeValuesBoxes.maxDescendedBlowupData =
      @Corollaries.maxDescendedBlowupData := by
  delta PowerFreeValuesBoxes.maxDescendedBlowupData Corollaries.maxDescendedBlowupData
  rfl

theorem corollariesInProof_24_agree :
    @PowerFreeValuesBoxes.corollariesInProof_24 =
      @Corollaries.corollariesInProof_24 := by
  delta PowerFreeValuesBoxes.corollariesInProof_24 Corollaries.corollariesInProof_24
  rw [maxDescendedBlowupData_2_agree]

theorem corollariesInProof_27_agree :
    @PowerFreeValuesBoxes.corollariesInProof_27 =
      @Corollaries.corollariesInProof_27 := by
  delta PowerFreeValuesBoxes.corollariesInProof_27 Corollaries.corollariesInProof_27
  rw [maxDescendedBlowupData_agree]

theorem corollariesInProof_76_agree :
    @PowerFreeValuesBoxes.corollariesInProof_76 =
      @Corollaries.corollariesInProof_76 := rfl

theorem IsPowerFree_agree :
    @PowerFreeValuesBoxes.IsPowerFree =
      @Corollaries.PowerFreeValues.IsPowerFree := rfl

theorem mvRootCountMod_agree :
    @PowerFreeValuesBoxes.mvRootCountMod =
      @Corollaries.PowerFreeValues.mvRootCountMod := rfl

theorem powerFreeLocalFactor_agree :
    @PowerFreeValuesBoxes.powerFreeLocalFactor =
      @Corollaries.PowerFreeValues.powerFreeLocalFactor := rfl

theorem powerFreePartialProduct_agree :
    @PowerFreeValuesBoxes.powerFreePartialProduct =
      @Corollaries.PowerFreeValues.powerFreePartialProduct := rfl

theorem mvPowerFreeDensity_agree :
    @PowerFreeValuesBoxes.mvPowerFreeDensity =
      @Corollaries.PowerFreeValues.mvPowerFreeDensity := rfl

theorem mvPowerFreeCount_agree :
    @PowerFreeValuesBoxes.mvPowerFreeCount =
      @Corollaries.PowerFreeValues.mvPowerFreeCount := rfl

theorem IsWideBox_agree :
    @PowerFreeValuesBoxes.IsWideBox =
      @Corollaries.PowerFreeValues.IsWideBox := rfl

theorem HasDegreeCoeffBound_agree :
    @PowerFreeValuesBoxes.HasDegreeCoeffBound =
      @Corollaries.PowerFreeValues.HasDegreeCoeffBound := rfl

theorem corollariesUpdateCondition_11_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_11 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_11 := rfl

theorem corollariesUpdateCondition_4_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_4 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_4 := rfl

theorem corollariesUpdateCondition_6_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_6 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_6 := rfl

theorem corollariesUpdateCondition_21_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_21 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_21 := rfl

theorem sInfInProof_agree :
    @PowerFreeValuesBoxes.sInfInProof =
      @Corollaries.PowerFreeValues.sInfInProof := rfl

theorem corollariesUpdateCondition_26_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_26 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_26 := rfl

theorem corollariesUpdateCondition_20_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_20 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_20 := by
  delta PowerFreeValuesBoxes.corollariesUpdateCondition_20 Corollaries.PowerFreeValues.corollariesUpdateCondition_20
  rfl

theorem corollariesUpdateCondition_15_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_15 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_15 := rfl

theorem corollariesUpdateCondition_19_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_19 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_19 := rfl

theorem corollariesUpdateCondition_16_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_16 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_16 := rfl

theorem corollariesUpdateCondition_10_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_10 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_10 := by
  delta PowerFreeValuesBoxes.corollariesUpdateCondition_10 Corollaries.PowerFreeValues.corollariesUpdateCondition_10
    PowerFreeValuesBoxes.corollariesUpdateCondition_10._f Corollaries.PowerFreeValues.corollariesUpdateCondition_10._f
  rw [corollariesUpdateCondition_20_agree]
  rfl

theorem corollariesUpdateCondition_25_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_25 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_25 := by
  delta PowerFreeValuesBoxes.corollariesUpdateCondition_25 Corollaries.PowerFreeValues.corollariesUpdateCondition_25
    PowerFreeValuesBoxes.corollariesUpdateCondition_25._f Corollaries.PowerFreeValues.corollariesUpdateCondition_25._f
  rw [corollariesUpdateCondition_20_agree]
  rfl

theorem corollariesUpdateCondition_29_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_29 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_29 := rfl

theorem corollariesUpdateCondition_27_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_27 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_27 := rfl

theorem corollariesUpdateCondition_14_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_14 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_14 := rfl

theorem corollariesUpdateCondition_22_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_22 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_22 := rfl

theorem rangeInProof_30_agree :
    @PowerFreeValuesBoxes.rangeInProof_30 =
      @Corollaries.PowerFreeValues.rangeInProof_30 := rfl

theorem corollariesUpdateCondition_23_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_23 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_23 := rfl

theorem corollariesUpdateCondition_31_agree :
    @PowerFreeValuesBoxes.corollariesUpdateCondition_31 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_31 := rfl

theorem rangeInProof_33_agree :
    @PowerFreeValuesBoxes.rangeInProof_33 =
      @Corollaries.PowerFreeValues.rangeInProof_33 := rfl

theorem arithmeticAbelianHeights_15_agree :
    @PowerFreeValuesBoxes.arithmeticAbelianHeights_15 =
      @Corollaries.PowerFreeValues.arithmeticAbelianHeights_15 := by
  delta PowerFreeValuesBoxes.arithmeticAbelianHeights_15 Corollaries.PowerFreeValues.arithmeticAbelianHeights_15
    PowerFreeValuesBoxes.arithmeticAbelianHeights_15._f Corollaries.PowerFreeValues.arithmeticAbelianHeights_15._f
  rw [corollariesUpdateCondition_10_agree]
  rfl

theorem sInfRange_agree :
    @PowerFreeValuesBoxes.sInfRange =
      @Corollaries.PowerFreeValues.sInfRange := by
  delta PowerFreeValuesBoxes.sInfRange Corollaries.PowerFreeValues.sInfRange
    PowerFreeValuesBoxes.sInfRange._f Corollaries.PowerFreeValues.sInfRange._f
  rw [corollariesUpdateCondition_25_agree, arithmeticAbelianHeights_15_agree]
  rfl

theorem powerFreeBoxThreshold_agree :
    @PowerFreeValuesBoxes.powerFreeBoxThreshold =
      @Corollaries.PowerFreeValues.powerFreeBoxThreshold := by
  delta PowerFreeValuesBoxes.powerFreeBoxThreshold Corollaries.PowerFreeValues.powerFreeBoxThreshold
  rw [sInfRange_agree, arithmeticAbelianHeights_15_agree]

theorem PowerFreeBoxBound_agree :
    @PowerFreeValuesBoxes.PowerFreeBoxBound =
      @Corollaries.PowerFreeValues.PowerFreeBoxBound := rfl

theorem statement_agree :
    PowerFreeValuesBoxes.Statement =
      Corollaries.PowerFreeValues.PowerFreeBoxBound
        (Corollaries.PowerFreeValues.powerFreeBoxThreshold
          (Corollaries.corollariesInProof_76 Corollaries.corollariesInProof_24 Corollaries.corollariesInProof_27
            Arithmetic.ExplicitConstantsForm.sharpConstant)) := by
  unfold PowerFreeValuesBoxes.Statement
  rw [PowerFreeBoxBound_agree, powerFreeBoxThreshold_agree, corollariesInProof_76_agree,
    corollariesInProof_24_agree, corollariesInProof_27_agree, sharpConstant_agree]

theorem theoremProved : PowerFreeValuesBoxes.Statement :=
  statement_agree.mpr Arithmetic.AckermannBounds.PowerFreeBoxes.powerFreeValues_boxDensity

end PowerFreeValuesBoxesProof
