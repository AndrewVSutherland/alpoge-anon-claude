import Statements.SquarefreeInShortIntervals
import P.DiophantineApplications.PolynomialValueRadicals.ExplicitConstantsFormLamIdentity

namespace SquarefreeInShortIntervalsProof

theorem tower_agree : @SquarefreeInShortIntervals.tower = @AbcStatement.tower := by
  delta SquarefreeInShortIntervals.tower AbcStatement.tower
  rfl

theorem abcStatementTower_4_agree :
    @SquarefreeInShortIntervals.abcStatementTower_4 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4 := by
  funext q t
  unfold SquarefreeInShortIntervals.abcStatementTower_4
    Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4
  rw [tower_agree]

theorem arithmeticExplicitInequalities_5_agree :
    @SquarefreeInShortIntervals.arithmeticExplicitInequalities_5 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_5 := rfl

theorem explicitInequalities_11_agree :
    @SquarefreeInShortIntervals.explicitInequalities_11 =
      @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11 := by
  unfold SquarefreeInShortIntervals.explicitInequalities_11
    Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11
  rw [arithmeticExplicitInequalities_5_agree, abcStatementTower_4_agree]

theorem arithmeticInProof_131_agree :
    @SquarefreeInShortIntervals.arithmeticInProof_131 =
      @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131 := by
  funext e H n
  unfold SquarefreeInShortIntervals.arithmeticInProof_131
    Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131
  rw [explicitInequalities_11_agree]

theorem corollariesUpdateCondition_3_agree :
    @SquarefreeInShortIntervals.corollariesUpdateCondition_3 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_3 := rfl

theorem corollariesUpdateCondition_17_agree :
    @SquarefreeInShortIntervals.corollariesUpdateCondition_17 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_17 := rfl

theorem corollariesUpdateCondition_8_agree :
    @SquarefreeInShortIntervals.corollariesUpdateCondition_8 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_8 := rfl

theorem corollariesUpdateCondition_34_agree :
    @SquarefreeInShortIntervals.corollariesUpdateCondition_34 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_34 := rfl

theorem corollariesUpdateCondition_30_agree :
    @SquarefreeInShortIntervals.corollariesUpdateCondition_30 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_30 := rfl

theorem corollariesUpdateCondition_12_agree :
    @SquarefreeInShortIntervals.corollariesUpdateCondition_12 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_12 := rfl

theorem corollariesUpdateCondition_18_agree :
    @SquarefreeInShortIntervals.corollariesUpdateCondition_18 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_18 := rfl

theorem corollariesUpdateCondition_32_agree :
    @SquarefreeInShortIntervals.corollariesUpdateCondition_32 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_32 := rfl

theorem corollariesUpdateCondition_7_agree :
    @SquarefreeInShortIntervals.corollariesUpdateCondition_7 =
      @Corollaries.PowerFreeValues.corollariesUpdateCondition_7 := rfl

theorem powerFreeShortIntervalThreshold_agree :
    @SquarefreeInShortIntervals.powerFreeShortIntervalThreshold =
      @Corollaries.PowerFreeValues.powerFreeShortIntervalThreshold := rfl

theorem squarefreeShortIntervalThreshold_agree :
    @SquarefreeInShortIntervals.squarefreeShortIntervalThreshold =
      @Corollaries.PowerFreeValues.squarefreeShortIntervalThreshold := rfl

theorem SquarefreeInShortIntervalBound_agree :
    @SquarefreeInShortIntervals.SquarefreeInShortIntervalBound =
      @Corollaries.PowerFreeValues.SquarefreeInShortIntervalBound := rfl

theorem statement_agree :
    SquarefreeInShortIntervals.Statement =
      Corollaries.PowerFreeValues.SquarefreeInShortIntervalBound fun a =>
        Corollaries.PowerFreeValues.squarefreeShortIntervalThreshold
          Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131 a 1 := by
  unfold SquarefreeInShortIntervals.Statement
  rw [SquarefreeInShortIntervalBound_agree, squarefreeShortIntervalThreshold_agree, arithmeticInProof_131_agree]

theorem theoremProved : SquarefreeInShortIntervals.Statement :=
  statement_agree.mpr Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.exists_squarefree_shortInterval

end SquarefreeInShortIntervalsProof
