import Statements.ExplicitAbcConsequences
import P.AbcPolynomialMethod.TowerConstants.AbcStatementTower

namespace ExplicitAbcConsequencesProof

theorem tower_agree : @ExplicitAbcConsequences.tower = @AbcStatement.tower := by
  delta ExplicitAbcConsequences.tower AbcStatement.tower
  rfl

theorem abcStatementTower_8_agree :
    @ExplicitAbcConsequences.abcStatementTower_8 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_8 := by
  funext n
  unfold ExplicitAbcConsequences.abcStatementTower_8
    Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_8
  rw [tower_agree]

theorem abcStatementTower_4_agree :
    @ExplicitAbcConsequences.abcStatementTower_4 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4 := by
  funext q t
  unfold ExplicitAbcConsequences.abcStatementTower_4
    Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4
  rw [tower_agree]

theorem PrimeCondition_6_agree :
    @ExplicitAbcConsequences.PrimeCondition_6 =
      @Corollaries.PrimeCondition_6 := rfl

theorem ArithmeticAbelianHeightsCondition_11_agree :
    @ExplicitAbcConsequences.ArithmeticAbelianHeightsCondition_11 =
      @Corollaries.ArithmeticAbelianHeightsCondition_11 := rfl

theorem primeFactorsSup_agree :
    @ExplicitAbcConsequences.primeFactorsSup =
      @Corollaries.primeFactorsSup := rfl

theorem nthSquarefree_agree :
    @ExplicitAbcConsequences.nthSquarefree =
      @Arithmetic.IntegerAbcCorollaries.nthSquarefree := rfl

theorem squarefreeGap_agree :
    @ExplicitAbcConsequences.squarefreeGap =
      @Arithmetic.IntegerAbcCorollaries.squarefreeGap := rfl

theorem squarefreeGapMoment_agree :
    @ExplicitAbcConsequences.squarefreeGapMoment =
      @Arithmetic.IntegerAbcCorollaries.squarefreeGapMoment := rfl

theorem primeFactorsFactorization_2_agree :
    @ExplicitAbcConsequences.primeFactorsFactorization_2 =
      @Arithmetic.IntegerAbcCorollaries.primeFactorsFactorization_2 := rfl

theorem idealInProof_18_agree :
    @ExplicitAbcConsequences.idealInProof_18 =
      @Arithmetic.IntegerAbcCorollaries.idealInProof_18 := rfl

theorem wallSunSunIndex_agree :
    @ExplicitAbcConsequences.wallSunSunIndex =
      @Arithmetic.IntegerAbcCorollaries.wallSunSunIndex := rfl

theorem arithmeticExplicitInequalities_4_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_4 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_4 := rfl

theorem factorialInProof_60_agree :
    @ExplicitAbcConsequences.factorialInProof_60 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.factorialInProof_60 := rfl

theorem arithmeticExplicitInequalities_30_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_30 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_30 := rfl

theorem factorialInProof_71_agree :
    @ExplicitAbcConsequences.factorialInProof_71 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.factorialInProof_71 := rfl

theorem arithmeticExplicitInequalities_31_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_31 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_31 := rfl

theorem arithmeticExplicitInequalities_13_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_13 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_13 := rfl

theorem arithmeticExplicitInequalities_7_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_7 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_7 := rfl

theorem arithmeticExplicitInequalities_22_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_22 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_22 := rfl

theorem arithmeticExplicitInequalities_6_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_6 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_6 := rfl

theorem factorialInProof_82_agree :
    @ExplicitAbcConsequences.factorialInProof_82 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.factorialInProof_82 := rfl

theorem arithmeticExplicitInequalities_26_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_26 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_26 := rfl

theorem squarefreeGapRate_agree :
    @ExplicitAbcConsequences.squarefreeGapRate =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.squarefreeGapRate := rfl

theorem SquarefreeGapMomentRate_agree :
    @ExplicitAbcConsequences.SquarefreeGapMomentRate =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.SquarefreeGapMomentRate := rfl

theorem IocCondition_agree :
    @ExplicitAbcConsequences.IocCondition =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.IocCondition := rfl

theorem CastRingHomSeparableCondition_15_agree :
    @ExplicitAbcConsequences.CastRingHomSeparableCondition_15 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.CastRingHomSeparableCondition_15 := rfl

theorem arithmeticExplicitInequalities_29_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_29 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_29 := rfl

theorem PrimeConditionCondition_13_agree :
    @ExplicitAbcConsequences.PrimeConditionCondition_13 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.PrimeConditionCondition_13 := rfl

theorem arithmeticExplicitInequalities_14_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_14 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_14 := rfl

theorem arithmeticExplicitInequalities_21_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_21 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_21 := rfl

theorem PrimeConditionNcardCondition_agree :
    @ExplicitAbcConsequences.PrimeConditionNcardCondition =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.PrimeConditionNcardCondition := rfl

theorem ArithmeticExplicitInequalities_agree :
    @ExplicitAbcConsequences.ArithmeticExplicitInequalities =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.ArithmeticExplicitInequalities := rfl

theorem arithmeticExplicitInequalities_8_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_8 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_8 := rfl

theorem arithmeticExplicitInequalities_10_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_10 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_10 := rfl

theorem arithmeticExplicitInequalities_27_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_27 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_27 := rfl

theorem arithmeticExplicitInequalities_25_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_25 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_25 := rfl

theorem arithmeticExplicitInequalities_24_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_24 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_24 := rfl

theorem arithmeticExplicitInequalities_19_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_19 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_19 := rfl

theorem rangeInProof_20_agree :
    @ExplicitAbcConsequences.rangeInProof_20 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.rangeInProof_20 := rfl

theorem NatAbsLogCondition_agree :
    @ExplicitAbcConsequences.NatAbsLogCondition =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.NatAbsLogCondition := rfl

theorem NatAbsCondition_3_agree :
    @ExplicitAbcConsequences.NatAbsCondition_3 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.NatAbsCondition_3 := rfl

theorem CardCondition_25_agree :
    @ExplicitAbcConsequences.CardCondition_25 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.CardCondition_25 := rfl

theorem arithmeticExplicitInequalities_28_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_28 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_28 := rfl

theorem arithmeticExplicitInequalities_35_agree :
    @ExplicitAbcConsequences.arithmeticExplicitInequalities_35 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_35 := rfl

theorem nonWallSunSunThreshold_agree :
    @ExplicitAbcConsequences.nonWallSunSunThreshold =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.nonWallSunSunThreshold := rfl

theorem NonWallSunSunBound_agree :
    @ExplicitAbcConsequences.NonWallSunSunBound =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.NonWallSunSunBound := rfl

open Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl in
theorem statement_agree :
    ExplicitAbcConsequences.Statement =
      (SquarefreeGapMomentRate (factorialInProof_60 abcStatementTower_4) ∧ IocCondition (factorialInProof_71 abcStatementTower_4) ∧
        PrimeConditionNcardCondition (arithmeticExplicitInequalities_14 abcStatementTower_8) ∧ ArithmeticExplicitInequalities (arithmeticExplicitInequalities_21 abcStatementTower_8) ∧
        PrimeConditionCondition_13 (arithmeticExplicitInequalities_29 abcStatementTower_8) ∧
        NatAbsLogCondition (arithmeticExplicitInequalities_8 (abcStatementTower_8 0)) ∧
        NatAbsCondition_3 (arithmeticExplicitInequalities_10 (abcStatementTower_8 0)) ∧ CastRingHomSeparableCondition_15 (arithmeticExplicitInequalities_13 abcStatementTower_4) ∧
        CardCondition_25 (rangeInProof_20 abcStatementTower_8) ∧
        NonWallSunSunBound 10 (nonWallSunSunThreshold (abcStatementTower_8 63))) := by
  unfold ExplicitAbcConsequences.Statement
  rw [SquarefreeGapMomentRate_agree, factorialInProof_60_agree, IocCondition_agree, factorialInProof_71_agree,
    PrimeConditionNcardCondition_agree, arithmeticExplicitInequalities_14_agree, ArithmeticExplicitInequalities_agree,
    arithmeticExplicitInequalities_21_agree, PrimeConditionCondition_13_agree, arithmeticExplicitInequalities_29_agree,
    NatAbsLogCondition_agree, arithmeticExplicitInequalities_8_agree, NatAbsCondition_3_agree,
    arithmeticExplicitInequalities_10_agree, CastRingHomSeparableCondition_15_agree,
    arithmeticExplicitInequalities_13_agree, CardCondition_25_agree, rangeInProof_20_agree, NonWallSunSunBound_agree,
    nonWallSunSunThreshold_agree, abcStatementTower_4_agree, abcStatementTower_8_agree]

theorem theoremProved : ExplicitAbcConsequences.Statement :=
  statement_agree.mpr Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.explicitAbcConsequences

end ExplicitAbcConsequencesProof
