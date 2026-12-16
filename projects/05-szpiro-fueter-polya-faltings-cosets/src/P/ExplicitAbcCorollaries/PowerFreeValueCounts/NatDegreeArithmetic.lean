module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticExplicitInequalities4
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.Corollaries

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

namespace ArithmeticExplicitInequalities_11

theorem szpiroConjectureEqRoot (r A : ℕ) :
    (1 : ℝ) - 1 / ((2 * (8 * r * (A + 1)) : ℕ) : ℝ) = 1 - powerSavingExponent r A / 2 := by
  unfold powerSavingExponent
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  rw [div_div, mul_comm (2 : ℝ)]

end ArithmeticExplicitInequalities_11

open ArithmeticExplicitInequalities_11 in
theorem natDegreeArithmetic : ArithmeticExplicitInequalities_11 := by
  intro Cb S hB hS f H k A hsep hr hH hk hF X
  have hL : NatDegreeCastRingHomCondition (3 * f.natDegree) (1 / 4) A := Arithmetic.PolynomialAbcCorollaries.unfoldArithmetic (by omega) hF
  have h8Impl : 8 ≤ 8 * f.natDegree * (A + 1) := by
    have := Nat.mul_le_mul hr (Nat.succ_le_succ (Nat.zero_le A))
    nlinarith
  have hmainImpl := hS f H k (8 * f.natDegree * (A + 1)) (Cb f.natDegree H A) hsep hr hH hk h8Impl
    (hB f H A hsep hr hH hL) X
  rw [szpiroConjectureEqRoot] at hmainImpl
  exact hmainImpl

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
