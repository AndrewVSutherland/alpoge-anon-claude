import Statements.PerfectPowerProgressions
import P.DiophantineApplications.PolynomialValueRadicals.ExplicitConstantsFormLamIdentity

namespace PerfectPowerProgressionsProof

theorem tower_agree : @PerfectPowerProgressions.tower = @AbcStatement.tower := by
  delta PerfectPowerProgressions.tower AbcStatement.tower
  rfl

theorem abcStatementTower_4_agree :
    @PerfectPowerProgressions.abcStatementTower_4 = @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4 := rfl

theorem arithmeticExplicitInequalities_5_agree :
    @PerfectPowerProgressions.arithmeticExplicitInequalities_5 = @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_5 := rfl

theorem explicitInequalities_11_agree :
    @PerfectPowerProgressions.explicitInequalities_11 = @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11 := rfl

theorem arithmeticInProof_131_agree :
    @PerfectPowerProgressions.arithmeticInProof_131 = @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131 := rfl

theorem arithmeticInProof_271_agree :
    @PerfectPowerProgressions.arithmeticInProof_271 = @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_271 := rfl

theorem progressionProduct_agree :
    @PerfectPowerProgressions.progressionProduct = @Corollaries.progressionProduct := rfl

theorem IsPerfectPowerProgression_agree :
    @PerfectPowerProgressions.IsPerfectPowerProgression = @Corollaries.IsPerfectPowerProgression := rfl

theorem corollariesInProof_215_agree :
    @PerfectPowerProgressions.corollariesInProof_215 = @Corollaries.corollariesInProof_215 := rfl

theorem maxInProof_64_agree :
    @PerfectPowerProgressions.maxInProof_64 = @Corollaries.maxInProof_64 := rfl

theorem corollariesInProof_323_agree :
    @PerfectPowerProgressions.corollariesInProof_323 = @Corollaries.corollariesInProof_323 := rfl

theorem maxInProof_63_agree :
    @PerfectPowerProgressions.maxInProof_63 = @Corollaries.maxInProof_63 := rfl

theorem maxInProof_75_agree :
    @PerfectPowerProgressions.maxInProof_75 = @Corollaries.maxInProof_75 := rfl

theorem maxRange_9_agree : @PerfectPowerProgressions.maxRange_9 = @Corollaries.maxRange_9 := rfl

theorem powerProgressionBound_agree :
    @PerfectPowerProgressions.powerProgressionBound = @Corollaries.powerProgressionBound := rfl

theorem theoremProved : PerfectPowerProgressions.Statement := by
  unfold PerfectPowerProgressions.Statement
  rw [IsPerfectPowerProgression_agree, powerProgressionBound_agree, arithmeticInProof_271_agree]
  exact @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.perfectPowerProgression_bounded

end PerfectPowerProgressionsProof
