import Mathlib

open Polynomial Finset

namespace Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_5.SumOverRangeDerivativeEvalTheory

def rangeCoeff_11 (p : Polynomial ℂ) (d j : ℕ) (r : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), if j < k then p.coeff k * r ^ (k - 1 - j) else 0

private theorem rangeIdentity_288 (p : Polynomial ℂ) (d : ℕ) (r s : ℂ) :
    ∑ j ∈ Finset.range d, rangeCoeff_11 p d j r * s ^ j =
      ∑ k ∈ Finset.range (d + 1), p.coeff k * ∑ j ∈ Finset.range k, s ^ j * r ^ (k - 1 - j) := by
  simp only [rangeCoeff_11, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have factorialInProof_2 : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hRangeIdentity_5 : (Finset.range d).filter (fun j => j < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, hRangeIdentity_5]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem rangeEqEval_3 {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r s : ℂ) :
    (s - r) * ∑ j ∈ Finset.range d, rangeCoeff_11 p d j r * s ^ j = p.eval s - p.eval r := by
  rw [rangeIdentity_288, Finset.mul_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hp) s,
    eval_eq_sum_range' (Nat.lt_succ_of_le hp) r, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

theorem rangeEqDerivative_2 {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r : ℂ) :
    ∑ j ∈ Finset.range d, rangeCoeff_11 p d j r * r ^ j = p.derivative.eval r := by
  rw [rangeIdentity_288, derivative_eval,
    sum_over_range' p (fun n => by simp) (d + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htermImpl : ∀ j ∈ Finset.range k, r ^ j * r ^ (k - 1 - j) = r ^ (k - 1) := by
    intro j hj
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hj
    omega
  rw [Finset.sum_congr rfl htermImpl, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem rangeEqDerivative {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (hNeInProof : p ≠ 0) (v : ℂ → ℂ)
    {s : ℂ} (hs : p.IsRoot s) :
    ∑ j ∈ Finset.range d, (∑ r ∈ p.roots.toFinset, v r * rangeCoeff_11 p d j r) * s ^ j =
      v s * p.derivative.eval s := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have hsmemImpl : s ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hNeInProof).mpr hs)
  rw [Finset.sum_eq_single_of_mem s hsmemImpl, rangeEqDerivative_2 hp]
  intro r hr hrs
  have oneLeExpExp : p.IsRoot r := (mem_roots hNeInProof).mp (Multiset.mem_toFinset.mp hr)
  have hzeroImpl := rangeEqEval_3 hp r s
  rw [hs.eq_zero, oneLeExpExp.eq_zero, sub_zero] at hzeroImpl
  rw [(mul_eq_zero.mp hzeroImpl).resolve_left (sub_ne_zero.mpr (Ne.symm hrs)), mul_zero]

end Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_5.SumOverRangeDerivativeEvalTheory
