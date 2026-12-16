import P.NumberFieldHouses.FixedDegreeWittVectors.Chart

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace PrimeCondition_14

private theorem sumEqFinsupp_2 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : ProjectiveVarietiesCondition dep) :
    ∑ l, mapDomainEqDegree p b l = Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) b := by
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end PrimeCondition_14

open PrimeCondition_14 in
theorem primeCondition_6 : PrimeCondition_14 := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [sumEqFinsupp_2]
  simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end Arithmetic.FixedDegree
