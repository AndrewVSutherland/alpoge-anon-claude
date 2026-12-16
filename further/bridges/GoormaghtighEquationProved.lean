import Statements.GoormaghtighEquation
import P.DiophantineApplications.PolynomialValueRadicals.ExplicitConstantsFormLamIdentity

namespace GoormaghtighEquationProof

theorem tower_agree : @GoormaghtighEquation.tower = @AbcStatement.tower := by
  delta GoormaghtighEquation.tower AbcStatement.tower
  rfl

theorem integerConstant_agree :
    @GoormaghtighEquation.integerConstant = @Arithmetic.ExplicitConstantsForm.integerConstant := rfl

theorem abcStatementTower_4_agree :
    @GoormaghtighEquation.abcStatementTower_4 = @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4 := rfl

theorem arithmeticExplicitInequalities_5_agree :
    @GoormaghtighEquation.arithmeticExplicitInequalities_5 = @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_5 := rfl

theorem explicitInequalities_11_agree :
    @GoormaghtighEquation.explicitInequalities_11 = @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11 := rfl

theorem arithmeticInProof_131_agree :
    @GoormaghtighEquation.arithmeticInProof_131 = @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.arithmeticInProof_131 := rfl

theorem factorialInProof_39_agree :
    @GoormaghtighEquation.factorialInProof_39 = @Corollaries.factorialInProof_39 := rfl

theorem factorialRange_6_agree :
    @GoormaghtighEquation.factorialRange_6 = @Corollaries.factorialRange_6 := rfl

theorem IsGoormaghtighSolution_agree :
    @GoormaghtighEquation.IsGoormaghtighSolution = @Corollaries.IsGoormaghtighSolution := rfl

theorem corollariesInProof_419_agree :
    @GoormaghtighEquation.corollariesInProof_419 = @Corollaries.corollariesInProof_419 := rfl

theorem corollariesInProof_459_agree :
    @GoormaghtighEquation.corollariesInProof_459 = @Corollaries.corollariesInProof_459 := rfl

theorem maxInProof_66_agree :
    @GoormaghtighEquation.maxInProof_66 = @Corollaries.maxInProof_66 := rfl

theorem GoormaghtighBound_agree :
    @GoormaghtighEquation.GoormaghtighBound = @Corollaries.GoormaghtighBound := rfl

theorem goormaghtighMax_agree :
    @GoormaghtighEquation.goormaghtighMax = @Corollaries.goormaghtighMax := rfl

theorem theoremProved : GoormaghtighEquation.Statement := by
  unfold GoormaghtighEquation.Statement
  rw [GoormaghtighBound_agree, goormaghtighMax_agree, integerConstant_agree, factorialRange_6_agree,
    arithmeticInProof_131_agree]
  exact Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.goormaghtigh_bounded

end GoormaghtighEquationProof
