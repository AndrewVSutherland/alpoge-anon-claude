import Statements.PowerFreeValuesPowerSaving
import P.DiophantineApplications.PowerFreeValueDensities.IntegerAndPrimeArguments

namespace PowerFreeValuesPowerSavingProof

theorem tower_agree : @PowerFreeValuesPowerSaving.tower = @AbcStatement.tower := by
  delta PowerFreeValuesPowerSaving.tower AbcStatement.tower
  rfl

theorem abcStatementTower_4_agree :
    @PowerFreeValuesPowerSaving.abcStatementTower_4 =
      @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4 := by
  funext q t
  unfold PowerFreeValuesPowerSaving.abcStatementTower_4
    Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4
  rw [tower_agree]

theorem IsPowerFree_agree :
    @PowerFreeValuesPowerSaving.IsPowerFree =
      @Arithmetic.PolynomialAbcCorollaries.IsPowerFree := rfl

theorem powerFreeCount_agree :
    @PowerFreeValuesPowerSaving.powerFreeCount =
      @Arithmetic.PolynomialAbcCorollaries.powerFreeCount := rfl

theorem rootCountMod_agree :
    @PowerFreeValuesPowerSaving.rootCountMod =
      @Arithmetic.PolynomialAbcCorollaries.rootCountMod := rfl

theorem powerFreeDensity_agree :
    @PowerFreeValuesPowerSaving.powerFreeDensity =
      @Arithmetic.PolynomialAbcCorollaries.powerFreeDensity := rfl

theorem powerSavingExponent_agree :
    @PowerFreeValuesPowerSaving.powerSavingExponent =
      @Arithmetic.PolynomialAbcCorollaries.powerSavingExponent := rfl

theorem minDiscr_agree :
    @PowerFreeValuesPowerSaving.minDiscr =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.minDiscr := rfl

theorem minDiscr_2_agree :
    @PowerFreeValuesPowerSaving.minDiscr_2 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.minDiscr_2 := rfl

theorem arithmeticExplicitInequalities_3_agree :
    @PowerFreeValuesPowerSaving.arithmeticExplicitInequalities_3 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_3 := rfl

theorem arithmeticExplicitInequalities_15_agree :
    @PowerFreeValuesPowerSaving.arithmeticExplicitInequalities_15 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_15 := rfl

theorem minDiscr_3_agree :
    @PowerFreeValuesPowerSaving.minDiscr_3 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.minDiscr_3 := rfl

theorem arithmeticExplicitInequalities_18_agree :
    @PowerFreeValuesPowerSaving.arithmeticExplicitInequalities_18 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_18 := rfl

theorem arithmeticExplicitInequalities_37_agree :
    @PowerFreeValuesPowerSaving.arithmeticExplicitInequalities_37 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_37 := rfl

theorem arithmeticExplicitInequalities_20_agree :
    @PowerFreeValuesPowerSaving.arithmeticExplicitInequalities_20 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_20 := rfl

theorem arithmeticExplicitInequalities_45_agree :
    @PowerFreeValuesPowerSaving.arithmeticExplicitInequalities_45 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_45 := rfl

theorem PowerFreeCountPowerSaving_agree :
    @PowerFreeValuesPowerSaving.PowerFreeCountPowerSaving =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.PowerFreeCountPowerSaving := rfl

theorem arithmeticExplicitInequalities_12_agree :
    @PowerFreeValuesPowerSaving.arithmeticExplicitInequalities_12 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_12 := rfl

theorem minDiscr_4_agree :
    @PowerFreeValuesPowerSaving.minDiscr_4 =
      @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.minDiscr_4 := rfl

theorem statement_agree :
    PowerFreeValuesPowerSaving.Statement =
      Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.PowerFreeCountPowerSaving
        (Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.minDiscr_4
          Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4)
        (Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_12
          Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4) := by
  unfold PowerFreeValuesPowerSaving.Statement
  rw [PowerFreeCountPowerSaving_agree, minDiscr_4_agree, arithmeticExplicitInequalities_12_agree,
    abcStatementTower_4_agree]

theorem theoremProved : PowerFreeValuesPowerSaving.Statement :=
  statement_agree.mpr Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.powerFreeValues_powerSaving

end PowerFreeValuesPowerSavingProof
