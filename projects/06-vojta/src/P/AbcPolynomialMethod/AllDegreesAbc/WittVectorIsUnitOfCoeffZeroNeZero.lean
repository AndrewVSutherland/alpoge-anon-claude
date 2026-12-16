import P.AbcPolynomialMethod.AllDegreesAbc.PrimeCoprimeCondition

namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework

theorem wittVectorIsUnitOfCoeffZeroNeZero_2 : PrimeCoprimeCondition_3 := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end Arithmetic.AllDegreesForm.WeightedHomogenization
