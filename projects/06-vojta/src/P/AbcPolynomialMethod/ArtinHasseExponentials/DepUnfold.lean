import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeDepCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeDepCondition_19

theorem wittVectorIdentity_134 (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (i : ℕ) (n : ℤ) :
    wittVector_28 p i ((n : WittVector p S)) = (n : WittVector p S) :=
  Function.iterate_fixed (map_intCast (WittVector.frobenius (p := p) (R := S)) n) i

end PrimeDepCondition_19

theorem depUnfold_2 : PrimeDepCondition_19 := by
  intro p _ ι _ _ dep c K _ z
  unfold depInProof_26 depInProof_23
  refine Finset.prod_congr rfl fun β _ => ?_
  simp only [wittVector_2, PrimeDepCondition_19.wittVectorIdentity_134, map_intCast]

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
