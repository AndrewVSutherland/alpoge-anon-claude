import Statements.AnchoredRationalDistanceHeight
import P.DiophantineApplications.ConsecutiveSquareValues.SquareValuesAndRationalDistances

namespace AnchoredRationalDistanceHeightProof

theorem tower_agree : @AnchoredRationalDistanceHeight.tower = @AbcStatement.tower := by
  delta AnchoredRationalDistanceHeight.tower AbcStatement.tower
  rfl

theorem lamIdentity_11_agree :
    @AnchoredRationalDistanceHeight.lamIdentity_11 = @Arithmetic.ExplicitConstantsForm.lamIdentity_11 := rfl

theorem abcStatementTower_4_agree :
    @AnchoredRationalDistanceHeight.abcStatementTower_4 = @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4 := rfl

theorem arithmeticExplicitInequalities_5_agree :
    @AnchoredRationalDistanceHeight.arithmeticExplicitInequalities_5 = @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_5 := rfl

theorem explicitInequalities_11_agree :
    @AnchoredRationalDistanceHeight.explicitInequalities_11 = @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11 := rfl

theorem arithmeticInProof_131_agree :
    @AnchoredRationalDistanceHeight.arithmeticInProof_131 = @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131 := rfl

theorem corollariesInProof_176_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_176 = @Corollaries.corollariesInProof_176 := rfl

theorem corollariesInProof_155_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_155 = @Corollaries.corollariesInProof_155 := rfl

theorem corollariesInProof_165_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_165 = @Corollaries.corollariesInProof_165 := rfl

theorem corollariesInProof_96_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_96 = @Corollaries.corollariesInProof_96 := rfl

theorem arithmeticAbelianHeights_7_agree :
    @AnchoredRationalDistanceHeight.arithmeticAbelianHeights_7 = @Corollaries.arithmeticAbelianHeights_7 := rfl

theorem corollariesInProof_54_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_54 = @Corollaries.corollariesInProof_54 := rfl

theorem corollariesInProof_115_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_115 = @Corollaries.corollariesInProof_115 := rfl

theorem corollariesInProof_325_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_325 = @Corollaries.corollariesInProof_325 := rfl

theorem corollariesInProof_191_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_191 = @Corollaries.corollariesInProof_191 := rfl

theorem corollariesInProof_291_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_291 = @Corollaries.corollariesInProof_291 := rfl

theorem corollariesInProof_95_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_95 = @Corollaries.corollariesInProof_95 := rfl

theorem corollariesInProof_100_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_100 = @Corollaries.corollariesInProof_100 := rfl

theorem corollariesInProof_102_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_102 = @Corollaries.corollariesInProof_102 := rfl

theorem factorialInProof_8_agree :
    @AnchoredRationalDistanceHeight.factorialInProof_8 = @Corollaries.factorialInProof_8 := rfl

theorem corollariesInProof_250_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_250 = @Corollaries.corollariesInProof_250 := rfl

theorem corollariesInProof_254_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_254 = @Corollaries.corollariesInProof_254 := rfl

theorem corollariesInProof_91_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_91 = @Corollaries.corollariesInProof_91 := rfl

theorem corollariesInProof_36_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_36 = @Corollaries.corollariesInProof_36 := rfl

theorem descendedBlowupData_agree :
    @AnchoredRationalDistanceHeight.descendedBlowupData = @Corollaries.descendedBlowupData := rfl

theorem maxDescendedBlowupData_2_agree : @AnchoredRationalDistanceHeight.maxDescendedBlowupData_2 = @Corollaries.maxDescendedBlowupData_2 := by
  delta AnchoredRationalDistanceHeight.maxDescendedBlowupData_2 Corollaries.maxDescendedBlowupData_2
  rfl

theorem maxDescendedBlowupData_agree : @AnchoredRationalDistanceHeight.maxDescendedBlowupData = @Corollaries.maxDescendedBlowupData := by
  delta AnchoredRationalDistanceHeight.maxDescendedBlowupData Corollaries.maxDescendedBlowupData
  rfl

theorem corollariesInProof_24_agree : @AnchoredRationalDistanceHeight.corollariesInProof_24 = @Corollaries.corollariesInProof_24 := by
  funext e H n
  unfold AnchoredRationalDistanceHeight.corollariesInProof_24 Corollaries.corollariesInProof_24
  rw [maxDescendedBlowupData_2_agree]

theorem corollariesInProof_27_agree : @AnchoredRationalDistanceHeight.corollariesInProof_27 = @Corollaries.corollariesInProof_27 := by
  funext e H n
  unfold AnchoredRationalDistanceHeight.corollariesInProof_27 Corollaries.corollariesInProof_27
  rw [maxDescendedBlowupData_agree]

theorem corollariesInProof_48_agree :
    @AnchoredRationalDistanceHeight.corollariesInProof_48 = @Corollaries.corollariesInProof_48 := rfl

theorem arithmeticInProof_91_agree :
    @AnchoredRationalDistanceHeight.arithmeticInProof_91 = @Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.arithmeticInProof_91 := by
  unfold AnchoredRationalDistanceHeight.arithmeticInProof_91 Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.arithmeticInProof_91
  rw [corollariesInProof_48_agree, corollariesInProof_24_agree, corollariesInProof_27_agree, lamIdentity_11_agree]

theorem arithmeticInProof_331_agree :
    @AnchoredRationalDistanceHeight.arithmeticInProof_331 = @Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.arithmeticInProof_331 := by
  funext e H d n
  unfold AnchoredRationalDistanceHeight.arithmeticInProof_331 Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.arithmeticInProof_331
  rw [arithmeticInProof_91_agree, arithmeticInProof_131_agree]

theorem IsRationalDistanceSet_agree :
    @AnchoredRationalDistanceHeight.IsRationalDistanceSet = @Corollaries.IsRationalDistanceSet := rfl

theorem affineLine_agree :
    @AnchoredRationalDistanceHeight.affineLine = @Corollaries.HeightOneSpectrumIsDedekindDomainTheory.affineLine := rfl

theorem NaiveHeightLE_agree :
    @AnchoredRationalDistanceHeight.NaiveHeightLE = @Corollaries.EffectiveNumberFieldBounds.NaiveHeightLE := rfl

theorem RationalDistHeightLE_agree :
    @AnchoredRationalDistanceHeight.RationalDistHeightLE = @Corollaries.EffectiveNumberFieldBounds.RationalDistHeightLE := rfl

theorem boxSumStep_agree :
    @AnchoredRationalDistanceHeight.boxSumStep = @Corollaries.EffectiveNumberFieldBounds.boxSumStep := rfl

theorem iterate99Pow_agree :
    @AnchoredRationalDistanceHeight.iterate99Pow = @Corollaries.EffectiveNumberFieldBounds.iterate99Pow := rfl

theorem IsAnchorFamily_agree :
    @AnchoredRationalDistanceHeight.IsAnchorFamily = @Corollaries.EffectiveNumberFieldBounds.IsAnchorFamily := rfl

theorem AnchorDistHeightLE_agree :
    @AnchoredRationalDistanceHeight.AnchorDistHeightLE = @Corollaries.EffectiveNumberFieldBounds.AnchorDistHeightLE := rfl

theorem IsLineOrCircle_agree :
    @AnchoredRationalDistanceHeight.IsLineOrCircle = @Corollaries.EffectiveNumberFieldBounds.IsLineOrCircle := rfl

theorem IsAnchoredDistanceSet_agree :
    @AnchoredRationalDistanceHeight.IsAnchoredDistanceSet = @Corollaries.EffectiveNumberFieldBounds.IsAnchoredDistanceSet := rfl

theorem AnchoredLineCircleExceptionHeight_agree :
    @AnchoredRationalDistanceHeight.AnchoredLineCircleExceptionHeight = @Corollaries.EffectiveNumberFieldBounds.AnchoredLineCircleExceptionHeight := rfl

theorem rangeInProof_9_agree :
    @AnchoredRationalDistanceHeight.rangeInProof_9 = @Corollaries.EffectiveNumberFieldBounds.rangeInProof_9 := rfl

theorem theoremProved : AnchoredRationalDistanceHeight.Statement := by
  unfold AnchoredRationalDistanceHeight.Statement
  rw [AnchoredLineCircleExceptionHeight_agree, rangeInProof_9_agree, arithmeticInProof_331_agree]
  exact Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.anchoredLineCircleExceptionHeight

end AnchoredRationalDistanceHeightProof
