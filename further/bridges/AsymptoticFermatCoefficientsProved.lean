import Statements.AsymptoticFermatCoefficients
import P.DiophantineApplications.ExplicitConsequences.MultiplesSquaresAndPowers

namespace AsymptoticFermatCoefficientsProof

theorem ht_agree : @AsymptoticFermatCoefficients.ht = @AbcStatement.ht := rfl

theorem tower_agree : @AsymptoticFermatCoefficients.tower = @AbcStatement.tower := by
  delta AsymptoticFermatCoefficients.tower AbcStatement.tower
  rfl

theorem lamIdentity_11_agree :
    @AsymptoticFermatCoefficients.lamIdentity_11 = @Arithmetic.ExplicitConstantsForm.lamIdentity_11 := rfl

theorem arithmeticExplicitInequalities_9_agree :
    @AsymptoticFermatCoefficients.arithmeticExplicitInequalities_9 = @Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_9 := rfl

theorem corollariesInProof_41_agree :
    @AsymptoticFermatCoefficients.corollariesInProof_41 = @Corollaries.corollariesInProof_41 := rfl

theorem AsymptoticFermatCoeffBound_agree :
    @AsymptoticFermatCoefficients.AsymptoticFermatCoeffBound = @Corollaries.AsymptoticFermatCoeffBound := rfl

theorem rangeInProof_21_agree :
    @AsymptoticFermatCoefficients.rangeInProof_21 = @Corollaries.rangeInProof_21 := rfl

theorem rangeInProof_50_agree :
    @AsymptoticFermatCoefficients.rangeInProof_50 = @Corollaries.rangeInProof_50 := rfl

theorem rangeInProof_57_agree :
    @AsymptoticFermatCoefficients.rangeInProof_57 = @Corollaries.rangeInProof_57 := rfl

theorem fermatExponentBound_agree :
    @AsymptoticFermatCoefficients.fermatExponentBound = @Corollaries.fermatExponentBound := rfl

theorem theoremProved : AsymptoticFermatCoefficients.Statement := by
  unfold AsymptoticFermatCoefficients.Statement
  rw [AsymptoticFermatCoeffBound_agree, fermatExponentBound_agree, lamIdentity_11_agree,
    arithmeticExplicitInequalities_9_agree, rangeInProof_21_agree, corollariesInProof_41_agree]
  exact Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.asymptoticFermat_coeff

end AsymptoticFermatCoefficientsProof
