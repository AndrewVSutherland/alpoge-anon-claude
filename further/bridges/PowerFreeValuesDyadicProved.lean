import Statements.PowerFreeValuesDyadic
import P.DiophantineApplications.PolynomialValueRadicals.ExplicitConstantsFormLamIdentity

namespace PowerFreeValuesDyadicProof

theorem tower_agree : @PowerFreeValuesDyadic.tower = @AbcStatement.tower := by
  delta PowerFreeValuesDyadic.tower AbcStatement.tower
  rfl

theorem abcStatementTower_4_agree :
    @PowerFreeValuesDyadic.abcStatementTower_4 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4 := by
  funext q t
  unfold PowerFreeValuesDyadic.abcStatementTower_4
    Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4
  rw [tower_agree]

theorem arithmeticExplicitInequalities_5_agree :
    @PowerFreeValuesDyadic.arithmeticExplicitInequalities_5 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_5 := rfl

theorem explicitInequalities_11_agree :
    @PowerFreeValuesDyadic.explicitInequalities_11 =
      @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11 := by
  unfold PowerFreeValuesDyadic.explicitInequalities_11
    Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11
  rw [arithmeticExplicitInequalities_5_agree, abcStatementTower_4_agree]

theorem arithmeticInProof_131_agree :
    @PowerFreeValuesDyadic.arithmeticInProof_131 =
      @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131 := by
  funext e H n
  unfold PowerFreeValuesDyadic.arithmeticInProof_131
    Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131
  rw [explicitInequalities_11_agree]

theorem corollariesUpdateCondition_3_agree :
    @PowerFreeValuesDyadic.corollariesUpdateCondition_3 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_3 := rfl

theorem corollariesUpdateCondition_17_agree :
    @PowerFreeValuesDyadic.corollariesUpdateCondition_17 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_17 := rfl

theorem corollariesUpdateCondition_8_agree :
    @PowerFreeValuesDyadic.corollariesUpdateCondition_8 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_8 := rfl

theorem corollariesUpdateCondition_34_agree :
    @PowerFreeValuesDyadic.corollariesUpdateCondition_34 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_34 := rfl

theorem corollariesUpdateCondition_30_agree :
    @PowerFreeValuesDyadic.corollariesUpdateCondition_30 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_30 := rfl

theorem corollariesUpdateCondition_12_agree :
    @PowerFreeValuesDyadic.corollariesUpdateCondition_12 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_12 := rfl

theorem corollariesUpdateCondition_18_agree :
    @PowerFreeValuesDyadic.corollariesUpdateCondition_18 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_18 := rfl

theorem corollariesUpdateCondition_32_agree :
    @PowerFreeValuesDyadic.corollariesUpdateCondition_32 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_32 := rfl

theorem corollariesUpdateCondition_7_agree :
    @PowerFreeValuesDyadic.corollariesUpdateCondition_7 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_7 := rfl

theorem powerFreeShortIntervalThreshold_agree :
    @PowerFreeValuesDyadic.powerFreeShortIntervalThreshold =
      @Corollaries.PowerFreeValues.powerFreeShortIntervalThreshold := rfl

theorem corollariesUpdateCondition_9_agree :
    @PowerFreeValuesDyadic.corollariesUpdateCondition_9 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_9 := rfl

theorem powerFreeDyadicThreshold_agree :
    @PowerFreeValuesDyadic.powerFreeDyadicThreshold =
      @Corollaries.PowerFreeValues.powerFreeDyadicThreshold := rfl

theorem IsPowerFree_agree :
    @PowerFreeValuesDyadic.IsPowerFree = @Corollaries.PowerFreeValues.IsPowerFree := rfl

theorem PowerFreeValueInDyadicBound_agree :
    @PowerFreeValuesDyadic.PowerFreeValueInDyadicBound =
      @Corollaries.PowerFreeValues.PowerFreeValueInDyadicBound := rfl

theorem statement_agree :
    PowerFreeValuesDyadic.Statement =
      Corollaries.PowerFreeValues.PowerFreeValueInDyadicBound
        (Corollaries.PowerFreeValues.powerFreeDyadicThreshold
          Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131) := by
  unfold PowerFreeValuesDyadic.Statement
  rw [PowerFreeValueInDyadicBound_agree, powerFreeDyadicThreshold_agree, arithmeticInProof_131_agree]

theorem theoremProved : PowerFreeValuesDyadic.Statement :=
  statement_agree.mpr Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.exists_powerFreeValue_Ioc_two_mul

end PowerFreeValuesDyadicProof
