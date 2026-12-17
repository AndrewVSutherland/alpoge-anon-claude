import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeDepCondition
import P.AbcPolynomialMethod.ArtinHasseExponentials.Shift
import P.AbcPolynomialMethod.ArtinHasseExponentials.MvPolynomialElimInr

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory MvPolynomial

namespace PrimeDepCondition_17

private theorem wittVectorIdentity_49 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (hS : (p : S) = 0) (hS' : (p : S') = 0) (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (wittVector_28 p i ξ) = wittVector_28 p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, wittVector_28, wittVector_28, ConstantCoeffEqCoeffPderivTheory.wittVectorEqCoeff_13 hS,
    ConstantCoeffEqCoeffPderivTheory.wittVectorEqCoeff_13 hS', map_pow, WittVector.map_coeff]

private theorem wittVectorIdentity_156 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {a b e : ℕ} {ξ η : WittVector p K} (h : wittVector_28 p (a + e) ξ = wittVector_28 p (b + e) η) :
    wittVector_28 p a ξ = wittVector_28 p b η := by
  refine ((WittVector.frobenius_bijective p K).injective.iterate e) ?_
  simpa only [wittVector_28, ← Function.iterate_add_apply, add_comm e] using h

end PrimeDepCondition_17

open PrimeDepCondition_17 in
theorem depMapProd_2 (h : PrimeDepCondition_13) : PrimeDepCondition_17 := by
  intro p _ ι _ _ dep c K _ _ _ A _ _ F D n hB hc y x hxy
  rw [charPIsLocalRing, map_prod, mvPolynomialLeCard, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hj : β.1.2 < dep β.1.1 := β.2
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by omega
  rw [h p dep c A (valueEqZero_53 K), e, outPrimeEq hc.zero β.2 _ (hB.nil β _), Pt.map,
    ← wittVectorIdentity_49 _ (CharP.cast_eq_zero K p) (valueEqZero_53 K)]
  congr 2
  refine wittVectorIdentity_156 (e := β.1.2 - k) ?_
  rw [show dep β.1.1 - 1 - (β.1.2 + 1 - 1 - k) + (β.1.2 - k) = dep β.1.1 - 1 by omega,
    show D + k + (β.1.2 - k) = D + β.1.2 by omega]
  exact (hxy β).symm

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
