import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeDepCondition
import P.AbcPolynomialMethod.ArtinHasseExponentials.InrGt

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory MvPolynomial

theorem depDepIdentity_4 : PrimeDepCondition_13 := by
  intro p _ ι _ _ dep c A _ hp z l i x
  rw [depIdentity_49, Algebra.algebraMap_self, RingHom.id_apply]
  refine prodCongrMemRangeEq (fun k hk => ?_) x
  rw [WittVector.map_coeff, valuationBoundEqInrGt hp l i hk, RingHom.coe_coe, map_pow, depEqCoeff, wittVector_28,
    wittVectorFrobenius hp]
  rfl

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
