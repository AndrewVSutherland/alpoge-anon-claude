module
public import P.AbcPolynomialMethod.AbcNullCertificates.ArithmeticMonicConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem castNeZeroOut : PrimeFinsuppCondition := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [WittVectorDegrees.depInProof_15, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

end Arithmetic.BinaryForms.MonicCondition
