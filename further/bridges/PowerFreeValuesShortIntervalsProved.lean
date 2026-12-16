import Statements.PowerFreeValuesShortIntervals
import P.DiophantineApplications.PolynomialValueRadicals.ExplicitConstantsFormLamIdentity

namespace PowerFreeValuesShortIntervalsProof

theorem tower_agree : @PowerFreeValuesShortIntervals.tower = @AbcStatement.tower := by
  delta PowerFreeValuesShortIntervals.tower AbcStatement.tower
  rfl

theorem abcStatementTower_4_agree :
    @PowerFreeValuesShortIntervals.abcStatementTower_4 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4 := by
  funext q t
  unfold PowerFreeValuesShortIntervals.abcStatementTower_4
    Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4
  rw [tower_agree]

theorem arithmeticExplicitInequalities_5_agree :
    @PowerFreeValuesShortIntervals.arithmeticExplicitInequalities_5 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_5 := rfl

theorem explicitInequalities_11_agree :
    @PowerFreeValuesShortIntervals.explicitInequalities_11 =
      @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11 := by
  unfold PowerFreeValuesShortIntervals.explicitInequalities_11
    Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11
  rw [arithmeticExplicitInequalities_5_agree, abcStatementTower_4_agree]

theorem arithmeticInProof_131_agree :
    @PowerFreeValuesShortIntervals.arithmeticInProof_131 =
      @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131 := by
  funext e H n
  unfold PowerFreeValuesShortIntervals.arithmeticInProof_131
    Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131
  rw [explicitInequalities_11_agree]

theorem corollariesUpdateCondition_3_agree :
    @PowerFreeValuesShortIntervals.corollariesUpdateCondition_3 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_3 := rfl

theorem corollariesUpdateCondition_17_agree :
    @PowerFreeValuesShortIntervals.corollariesUpdateCondition_17 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_17 := rfl

theorem corollariesUpdateCondition_8_agree :
    @PowerFreeValuesShortIntervals.corollariesUpdateCondition_8 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_8 := rfl

theorem corollariesUpdateCondition_34_agree :
    @PowerFreeValuesShortIntervals.corollariesUpdateCondition_34 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_34 := rfl

theorem corollariesUpdateCondition_30_agree :
    @PowerFreeValuesShortIntervals.corollariesUpdateCondition_30 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_30 := rfl

theorem corollariesUpdateCondition_12_agree :
    @PowerFreeValuesShortIntervals.corollariesUpdateCondition_12 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_12 := rfl

theorem corollariesUpdateCondition_18_agree :
    @PowerFreeValuesShortIntervals.corollariesUpdateCondition_18 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_18 := rfl

theorem corollariesUpdateCondition_32_agree :
    @PowerFreeValuesShortIntervals.corollariesUpdateCondition_32 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_32 := rfl

theorem corollariesUpdateCondition_7_agree :
    @PowerFreeValuesShortIntervals.corollariesUpdateCondition_7 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_7 := rfl

theorem powerFreeShortIntervalThreshold_agree :
    @PowerFreeValuesShortIntervals.powerFreeShortIntervalThreshold =
      @Corollaries.PowerFreeValues.powerFreeShortIntervalThreshold := rfl

theorem IsPowerFree_agree :
    @PowerFreeValuesShortIntervals.IsPowerFree = @Corollaries.PowerFreeValues.IsPowerFree := rfl

theorem rootCountMod_agree :
    @PowerFreeValuesShortIntervals.rootCountMod = @Corollaries.PowerFreeValues.rootCountMod := rfl

theorem powerFreeDensity_agree :
    @PowerFreeValuesShortIntervals.powerFreeDensity = @Corollaries.PowerFreeValues.powerFreeDensity := rfl

theorem powerFreeCountIoc_agree :
    @PowerFreeValuesShortIntervals.powerFreeCountIoc = @Corollaries.PowerFreeValues.powerFreeCountIoc := rfl

theorem PowerFreeShortIntervalBound_agree :
    @PowerFreeValuesShortIntervals.PowerFreeShortIntervalBound =
      @Corollaries.PowerFreeValues.PowerFreeShortIntervalBound := rfl

theorem statement_agree :
    PowerFreeValuesShortIntervals.Statement =
      Corollaries.PowerFreeValues.PowerFreeShortIntervalBound
        (Corollaries.PowerFreeValues.powerFreeShortIntervalThreshold
          Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131) := by
  unfold PowerFreeValuesShortIntervals.Statement
  rw [PowerFreeShortIntervalBound_agree, powerFreeShortIntervalThreshold_agree, arithmeticInProof_131_agree]

theorem theoremProved : PowerFreeValuesShortIntervals.Statement :=
  statement_agree.mpr Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.powerFreeValues_shortIntervals

end PowerFreeValuesShortIntervalsProof
