module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.IccCardCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

namespace IccArithmeticFunctionCondition

theorem depBound_2 (hP : IccEvalCorollariesCondition) (f : ℤ[X]) (k X d : ℕ) (hd : 1 ≤ d) :
    |(ArithmeticFunction.moebius d : ℝ) * iccEval f (d ^ k) X -
        X * ((ArithmeticFunction.moebius d : ℝ) * rootCountMod f (d ^ k) / (d : ℝ) ^ k)| ≤
      |(ArithmeticFunction.moebius d : ℝ)| * rootCountMod f (d ^ k) := by
  have h := hP f (d ^ k) X (Nat.one_le_pow _ _ hd)
  push_cast at h
  have e : (ArithmeticFunction.moebius d : ℝ) * iccEval f (d ^ k) X -
        X * ((ArithmeticFunction.moebius d : ℝ) * rootCountMod f (d ^ k) / (d : ℝ) ^ k) =
      (ArithmeticFunction.moebius d : ℝ) * ((iccEval f (d ^ k) X : ℝ) - X * rootCountMod f (d ^ k) / (d : ℝ) ^ k) := by
    ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem arithmeticFunctionMoebius_4 (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| = if Squarefree d then 1 else 0 := by
  split_ifs with h
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

end IccArithmeticFunctionCondition

open IccArithmeticFunctionCondition in
theorem mulSumSumSubDistrib (hP : IccEvalCorollariesCondition) : IccArithmeticFunctionCondition := by
  intro f k Y X _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ) * iccEval f (d ^ k) X -
          X * ((ArithmeticFunction.moebius d : ℝ) * rootCountMod f (d ^ k) / (d : ℝ) ^ k)|
      ≤ ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ)| * rootCountMod f (d ^ k) :=
        Finset.sum_le_sum fun d hd => depBound_2 hP f k X d (Finset.mem_Icc.mp hd).1
    _ = ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (rootCountMod f (d ^ k) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [arithmeticFunctionMoebius_4]
        split_ifs <;> simp

end Arithmetic.PolynomialAbcCorollaries
