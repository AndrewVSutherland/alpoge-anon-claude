import P.NumberFieldHouses.SlopeTwoReduction.PrimeMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace RenameXCoeffMkTheory

theorem aevalIdentityIdentity_73 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    renameElimInr K n f ((aevalIdentity p (fun _ : ι => n) K l).coeff 0) = (aevalIdentity p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end RenameXCoeffMkTheory

theorem grpOverAevalX : PrimeGrpOverCondition := by
  intro p _ K _ ι ι' n f l
  rw [grpOver, grpOver, aeval_X, aeval_X, map_pow, RenameXCoeffMkTheory.aevalIdentityIdentity_73]

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
