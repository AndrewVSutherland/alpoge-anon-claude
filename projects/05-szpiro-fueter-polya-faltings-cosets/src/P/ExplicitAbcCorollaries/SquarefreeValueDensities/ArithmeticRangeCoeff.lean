module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.NatDegreeCastRingHomCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial NumberField

theorem arithmeticRangeCoeff : NumberFieldArithmeticCondition_3 := by
  intro F _ _ g a b hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  simp only [Arithmetic.BinaryForms.rangeCoeff, mvPolynomialInProof_186, MvPolynomial.eval_mul, MvPolynomial.eval_X, map_sum,
    MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rw [aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpowImpl : (b : F) ^ (g.natDegree + 1) = b * b ^ (g.natDegree - i) * b ^ i := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    congr 1
    omega
  rw [Algebra.smul_def, div_pow, hpowImpl]
  field_simp

end Arithmetic.PolynomialAbcCorollaries
