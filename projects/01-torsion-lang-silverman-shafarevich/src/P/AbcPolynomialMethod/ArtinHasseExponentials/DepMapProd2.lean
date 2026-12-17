import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeDepCondition

namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory MvPolynomial

theorem depMapProd : PrimeDepCondition_18 := by
  intro p _ ι _ dep c K _ y hc
  rw [depInProof_26, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [rangeCoeffIdentity, constantCoeff_X, oneIdentity_81 hc]

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
