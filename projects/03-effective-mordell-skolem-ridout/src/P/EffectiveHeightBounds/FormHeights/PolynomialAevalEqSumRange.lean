module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth5

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

theorem polynomialAevalEqSumRange : PolynomialNatDegreeCondition_11 := by
  intro F _ σ k α P hP
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • σ α ^ i) (k + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [arithmeticRoth_66, supportInProof, map_pow, zsmul_eq_mul, mul_comm]

end Arithmetic.Roth.Subspace
