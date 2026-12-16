import Statements.AsymptoticFermat
import P.DiophantineApplications.ExplicitConsequences.MultiplesSquaresAndPowers

namespace AsymptoticFermatProof

theorem tower_agree : @AsymptoticFermat.tower = @AbcStatement.tower := by
  delta AsymptoticFermat.tower AbcStatement.tower
  rfl

theorem lamIdentity_11_agree :
    @AsymptoticFermat.lamIdentity_11 = @Arithmetic.ExplicitConstantsForm.lamIdentity_11 := rfl

theorem arithmeticExplicitInequalities_9_agree :
    @AsymptoticFermat.arithmeticExplicitInequalities_9 = @Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_9 := rfl

theorem corollariesInProof_41_agree :
    @AsymptoticFermat.corollariesInProof_41 = @Corollaries.corollariesInProof_41 := rfl

theorem AsymptoticFermatBound_agree :
    @AsymptoticFermat.AsymptoticFermatBound = @Corollaries.AsymptoticFermatBound := rfl

theorem rangeInProof_21_agree :
    @AsymptoticFermat.rangeInProof_21 = @Corollaries.rangeInProof_21 := rfl

theorem rangeInProof_50_agree :
    @AsymptoticFermat.rangeInProof_50 = @Corollaries.rangeInProof_50 := rfl

theorem rangeInProof_57_agree :
    @AsymptoticFermat.rangeInProof_57 = @Corollaries.rangeInProof_57 := rfl

theorem fermatExponentBound_agree :
    @AsymptoticFermat.fermatExponentBound = @Corollaries.fermatExponentBound := rfl

theorem theoremProved : AsymptoticFermat.Statement := by
  unfold AsymptoticFermat.Statement
  rw [AsymptoticFermatBound_agree, fermatExponentBound_agree, lamIdentity_11_agree,
    arithmeticExplicitInequalities_9_agree, rangeInProof_21_agree, corollariesInProof_41_agree]
  exact Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.asymptoticFermat

end AsymptoticFermatProof
