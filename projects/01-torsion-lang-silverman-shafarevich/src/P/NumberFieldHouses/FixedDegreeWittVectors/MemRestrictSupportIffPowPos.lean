import P.NumberFieldHouses.FixedDegreeWittVectors.Chart

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace PrimeSupportCondition_2

theorem sumEqSupport {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : ProjectiveVarietiesCondition dep) :
    ∑ l, mapDomainEqDegree p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem finsuppIdentity_4 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ProjectiveVarietiesCondition fun _ : ι => m + 1) : asIdealEqP p 1 b = ((∑ l, mapDomainEqDegree p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sumEqSupport]
  simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end PrimeSupportCondition_2

theorem memRestrictSupportIffPowPos : PrimeSupportCondition_2 := by
  intro p _ m K ι _ _ _ P d h
  rw [submoduleDep, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show asIdealEqP p 1 b ≤ d
  rw [PrimeSupportCondition_2.finsuppIdentity_4, div_le_iff₀ hp]
  exact_mod_cast h b hb

end Arithmetic.FixedDegree
