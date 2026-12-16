import Statements.SquarefreeShortIntervals
import P.DiophantineApplications.PolynomialValueRadicals.ExplicitConstantsFormLamIdentity

namespace SquarefreeShortIntervalsProof

theorem tower_agree : @SquarefreeShortIntervals.tower = @AbcStatement.tower := by
  delta SquarefreeShortIntervals.tower AbcStatement.tower
  rfl

theorem abcStatementTower_4_agree :
    @SquarefreeShortIntervals.abcStatementTower_4 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4 := by
  funext q t
  unfold SquarefreeShortIntervals.abcStatementTower_4
    Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4
  rw [tower_agree]

theorem arithmeticExplicitInequalities_5_agree :
    @SquarefreeShortIntervals.arithmeticExplicitInequalities_5 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_5 := rfl

theorem explicitInequalities_11_agree :
    @SquarefreeShortIntervals.explicitInequalities_11 =
      @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11 := by
  unfold SquarefreeShortIntervals.explicitInequalities_11
    Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11
  rw [arithmeticExplicitInequalities_5_agree, abcStatementTower_4_agree]

theorem arithmeticInProof_131_agree :
    @SquarefreeShortIntervals.arithmeticInProof_131 =
      @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131 := by
  funext e H n
  unfold SquarefreeShortIntervals.arithmeticInProof_131
    Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131
  rw [explicitInequalities_11_agree]

theorem corollariesUpdateCondition_3_agree :
    @SquarefreeShortIntervals.corollariesUpdateCondition_3 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_3 := rfl

theorem corollariesUpdateCondition_17_agree :
    @SquarefreeShortIntervals.corollariesUpdateCondition_17 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_17 := rfl

theorem corollariesUpdateCondition_8_agree :
    @SquarefreeShortIntervals.corollariesUpdateCondition_8 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_8 := rfl

theorem corollariesUpdateCondition_34_agree :
    @SquarefreeShortIntervals.corollariesUpdateCondition_34 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_34 := rfl

theorem corollariesUpdateCondition_30_agree :
    @SquarefreeShortIntervals.corollariesUpdateCondition_30 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_30 := rfl

theorem corollariesUpdateCondition_12_agree :
    @SquarefreeShortIntervals.corollariesUpdateCondition_12 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_12 := rfl

theorem corollariesUpdateCondition_18_agree :
    @SquarefreeShortIntervals.corollariesUpdateCondition_18 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_18 := rfl

theorem corollariesUpdateCondition_32_agree :
    @SquarefreeShortIntervals.corollariesUpdateCondition_32 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_32 := rfl

theorem corollariesUpdateCondition_7_agree :
    @SquarefreeShortIntervals.corollariesUpdateCondition_7 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_7 := rfl

theorem powerFreeShortIntervalThreshold_agree :
    @SquarefreeShortIntervals.powerFreeShortIntervalThreshold =
      @Corollaries.PowerFreeValues.powerFreeShortIntervalThreshold := rfl

theorem squarefreeShortIntervalThreshold_agree :
    @SquarefreeShortIntervals.squarefreeShortIntervalThreshold =
      @Corollaries.PowerFreeValues.squarefreeShortIntervalThreshold := rfl

theorem SquarefreeShortIntervalBound_agree :
    @SquarefreeShortIntervals.SquarefreeShortIntervalBound =
      @Corollaries.PowerFreeValues.SquarefreeShortIntervalBound := rfl

theorem statement_agree :
    SquarefreeShortIntervals.Statement =
      Corollaries.PowerFreeValues.SquarefreeShortIntervalBound
        (Corollaries.PowerFreeValues.squarefreeShortIntervalThreshold
          Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131) := by
  unfold SquarefreeShortIntervals.Statement
  rw [SquarefreeShortIntervalBound_agree, squarefreeShortIntervalThreshold_agree, arithmeticInProof_131_agree]

theorem theoremProved : SquarefreeShortIntervals.Statement :=
  statement_agree.mpr Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.squarefree_shortIntervals

end SquarefreeShortIntervalsProof
