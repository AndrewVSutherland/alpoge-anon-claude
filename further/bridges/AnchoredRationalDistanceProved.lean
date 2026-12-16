import Statements.AnchoredRationalDistance
import P.DiophantineApplications.ConsecutiveSquareValues.SquareValuesAndRationalDistances

namespace AnchoredRationalDistanceProof

theorem tower_agree : @AnchoredRationalDistance.tower = @AbcStatement.tower := by
  delta AnchoredRationalDistance.tower AbcStatement.tower
  rfl

theorem lamIdentity_11_agree :
    @AnchoredRationalDistance.lamIdentity_11 = @Arithmetic.ExplicitConstantsForm.lamIdentity_11 := rfl

theorem abcStatementTower_4_agree :
    @AnchoredRationalDistance.abcStatementTower_4 = @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4 := rfl

theorem arithmeticExplicitInequalities_5_agree :
    @AnchoredRationalDistance.arithmeticExplicitInequalities_5 = @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_5 := rfl

theorem explicitInequalities_11_agree :
    @AnchoredRationalDistance.explicitInequalities_11 = @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11 := rfl

theorem arithmeticInProof_131_agree :
    @AnchoredRationalDistance.arithmeticInProof_131 = @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131 := rfl

theorem corollariesInProof_176_agree :
    @AnchoredRationalDistance.corollariesInProof_176 = @Corollaries.corollariesInProof_176 := rfl

theorem corollariesInProof_155_agree :
    @AnchoredRationalDistance.corollariesInProof_155 = @Corollaries.corollariesInProof_155 := rfl

theorem corollariesInProof_165_agree :
    @AnchoredRationalDistance.corollariesInProof_165 = @Corollaries.corollariesInProof_165 := rfl

theorem corollariesInProof_96_agree :
    @AnchoredRationalDistance.corollariesInProof_96 = @Corollaries.corollariesInProof_96 := rfl

theorem arithmeticAbelianHeights_7_agree :
    @AnchoredRationalDistance.arithmeticAbelianHeights_7 = @Corollaries.arithmeticAbelianHeights_7 := rfl

theorem corollariesInProof_54_agree :
    @AnchoredRationalDistance.corollariesInProof_54 = @Corollaries.corollariesInProof_54 := rfl

theorem corollariesInProof_115_agree :
    @AnchoredRationalDistance.corollariesInProof_115 = @Corollaries.corollariesInProof_115 := rfl

theorem corollariesInProof_325_agree :
    @AnchoredRationalDistance.corollariesInProof_325 = @Corollaries.corollariesInProof_325 := rfl

theorem corollariesInProof_191_agree :
    @AnchoredRationalDistance.corollariesInProof_191 = @Corollaries.corollariesInProof_191 := rfl

theorem corollariesInProof_291_agree :
    @AnchoredRationalDistance.corollariesInProof_291 = @Corollaries.corollariesInProof_291 := rfl

theorem corollariesInProof_95_agree :
    @AnchoredRationalDistance.corollariesInProof_95 = @Corollaries.corollariesInProof_95 := rfl

theorem corollariesInProof_100_agree :
    @AnchoredRationalDistance.corollariesInProof_100 = @Corollaries.corollariesInProof_100 := rfl

theorem corollariesInProof_102_agree :
    @AnchoredRationalDistance.corollariesInProof_102 = @Corollaries.corollariesInProof_102 := rfl

theorem factorialInProof_8_agree :
    @AnchoredRationalDistance.factorialInProof_8 = @Corollaries.factorialInProof_8 := rfl

theorem corollariesInProof_250_agree :
    @AnchoredRationalDistance.corollariesInProof_250 = @Corollaries.corollariesInProof_250 := rfl

theorem corollariesInProof_254_agree :
    @AnchoredRationalDistance.corollariesInProof_254 = @Corollaries.corollariesInProof_254 := rfl

theorem corollariesInProof_91_agree :
    @AnchoredRationalDistance.corollariesInProof_91 = @Corollaries.corollariesInProof_91 := rfl

theorem corollariesInProof_36_agree :
    @AnchoredRationalDistance.corollariesInProof_36 = @Corollaries.corollariesInProof_36 := rfl

theorem descendedBlowupData_agree :
    @AnchoredRationalDistance.descendedBlowupData = @Corollaries.descendedBlowupData := rfl

theorem maxDescendedBlowupData_2_agree : @AnchoredRationalDistance.maxDescendedBlowupData_2 = @Corollaries.maxDescendedBlowupData_2 := by
  delta AnchoredRationalDistance.maxDescendedBlowupData_2 Corollaries.maxDescendedBlowupData_2
  rfl

theorem maxDescendedBlowupData_agree : @AnchoredRationalDistance.maxDescendedBlowupData = @Corollaries.maxDescendedBlowupData := by
  delta AnchoredRationalDistance.maxDescendedBlowupData Corollaries.maxDescendedBlowupData
  rfl

theorem corollariesInProof_24_agree : @AnchoredRationalDistance.corollariesInProof_24 = @Corollaries.corollariesInProof_24 := by
  funext e H n
  unfold AnchoredRationalDistance.corollariesInProof_24 Corollaries.corollariesInProof_24
  rw [maxDescendedBlowupData_2_agree]

theorem corollariesInProof_27_agree : @AnchoredRationalDistance.corollariesInProof_27 = @Corollaries.corollariesInProof_27 := by
  funext e H n
  unfold AnchoredRationalDistance.corollariesInProof_27 Corollaries.corollariesInProof_27
  rw [maxDescendedBlowupData_agree]

theorem corollariesInProof_48_agree :
    @AnchoredRationalDistance.corollariesInProof_48 = @Corollaries.corollariesInProof_48 := rfl

theorem arithmeticInProof_91_agree :
    @AnchoredRationalDistance.arithmeticInProof_91 = @Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.arithmeticInProof_91 := by
  unfold AnchoredRationalDistance.arithmeticInProof_91 Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.arithmeticInProof_91
  rw [corollariesInProof_48_agree, corollariesInProof_24_agree, corollariesInProof_27_agree, lamIdentity_11_agree]

theorem arithmeticInProof_331_agree :
    @AnchoredRationalDistance.arithmeticInProof_331 = @Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.arithmeticInProof_331 := by
  funext e H d n
  unfold AnchoredRationalDistance.arithmeticInProof_331 Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.arithmeticInProof_331
  rw [arithmeticInProof_91_agree, arithmeticInProof_131_agree]

theorem IsRationalDistanceSet_agree :
    @AnchoredRationalDistance.IsRationalDistanceSet = @Corollaries.IsRationalDistanceSet := rfl

theorem affineLine_agree :
    @AnchoredRationalDistance.affineLine = @Corollaries.HeightOneSpectrumIsDedekindDomainTheory.affineLine := rfl

theorem NaiveHeightLE_agree :
    @AnchoredRationalDistance.NaiveHeightLE = @Corollaries.EffectiveNumberFieldBounds.NaiveHeightLE := rfl

theorem RationalDistHeightLE_agree :
    @AnchoredRationalDistance.RationalDistHeightLE = @Corollaries.EffectiveNumberFieldBounds.RationalDistHeightLE := rfl

theorem boxSumStep_agree :
    @AnchoredRationalDistance.boxSumStep = @Corollaries.EffectiveNumberFieldBounds.boxSumStep := rfl

theorem iterate99Pow_agree :
    @AnchoredRationalDistance.iterate99Pow = @Corollaries.EffectiveNumberFieldBounds.iterate99Pow := rfl

theorem IsAnchorFamily_agree :
    @AnchoredRationalDistance.IsAnchorFamily = @Corollaries.EffectiveNumberFieldBounds.IsAnchorFamily := rfl

theorem AnchorDistHeightLE_agree :
    @AnchoredRationalDistance.AnchorDistHeightLE = @Corollaries.EffectiveNumberFieldBounds.AnchorDistHeightLE := rfl

theorem IsLineOrCircle_agree :
    @AnchoredRationalDistance.IsLineOrCircle = @Corollaries.EffectiveNumberFieldBounds.IsLineOrCircle := rfl

theorem IsAnchoredDistanceSet_agree :
    @AnchoredRationalDistance.IsAnchoredDistanceSet = @Corollaries.EffectiveNumberFieldBounds.IsAnchoredDistanceSet := rfl

theorem AnchoredLineCircleOrHeight_agree :
    @AnchoredRationalDistance.AnchoredLineCircleOrHeight = @Corollaries.EffectiveNumberFieldBounds.AnchoredLineCircleOrHeight := rfl

theorem AnchoredLineCircleOrCard_agree :
    @AnchoredRationalDistance.AnchoredLineCircleOrCard = @Corollaries.EffectiveNumberFieldBounds.AnchoredLineCircleOrCard := rfl

theorem AnchoredOnAlgebraicCurve_agree :
    @AnchoredRationalDistance.AnchoredOnAlgebraicCurve = @Corollaries.EffectiveNumberFieldBounds.AnchoredOnAlgebraicCurve := rfl

theorem AnchoredPorous_agree :
    @AnchoredRationalDistance.AnchoredPorous = @Corollaries.EffectiveNumberFieldBounds.AnchoredPorous := rfl

theorem rangeInProof_9_agree :
    @AnchoredRationalDistance.rangeInProof_9 = @Corollaries.EffectiveNumberFieldBounds.rangeInProof_9 := rfl

theorem theoremProved : AnchoredRationalDistance.Statement := by
  unfold AnchoredRationalDistance.Statement
  rw [AnchoredLineCircleOrHeight_agree, AnchoredLineCircleOrCard_agree, AnchoredOnAlgebraicCurve_agree,
    AnchoredPorous_agree, rangeInProof_9_agree, arithmeticInProof_331_agree]
  exact Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.anchoredRationalDistance

end AnchoredRationalDistanceProof
