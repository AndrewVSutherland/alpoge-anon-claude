module

public import P.AbcRelativeForms.TaylorHenselLifting.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound
open Polynomial

namespace PowerSeriesMonicCondition

variable {L : Type} [Field L]

theorem orderEqMul {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0) (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2 ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end PowerSeriesMonicCondition

open PowerSeriesMonicCondition in
theorem hunitOrder : PowerSeriesMonicCondition := by
  intro L _ P y hP hunit oneLeExpExp hy
  by_contra h0
  set m := y.order.toNat
  have hymImpl : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [hymImpl, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have hPowerSeriesDistinct : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := orderEqMul (hPowerSeriesDistinct k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) hymImpl k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk hNeInProof
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm hNeInProof)
      apply PowerSeries.coeff_of_lt_order
      rw [orderEqMul (hPowerSeriesDistinct k hk) hymImpl k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [oneLeExpExp, map_zero] at key
  exact key rfl

end Arithmetic.Variants.Toolkit.SymbolBound
