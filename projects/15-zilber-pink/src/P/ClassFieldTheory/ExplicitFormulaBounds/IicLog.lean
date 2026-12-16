import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.LogBound3

namespace DeductionImpl
namespace VonMangoldtArithmeticFunctionTheory

open Complex

theorem iicLog_2 (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (ha1Impl : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hbpImpl : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (hArithmeticFunctionBound : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k) (x : ℝ) (hx : 2 ≤ x) (hx' : x ≤ 3000) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - StarIdentityConstantCoeffCondition x| ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  have hLogIdentity_8 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ √x := Real.sqrt_nonneg x
  have hT : 0 ≤ 3 / 2 * √x * Real.log x := by positivity
  have hak : ∀ k ∈ Finset.Iic ⌊x⌋₊, a k ≤ if IsPrimePow k then n else 0 := by
    intro k _
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have : a k = 0 := by
        interval_cases k
        · exact ha0
        · exact ha1Impl
      rw [this]; split_ifs <;> linarith
    · have hLogEqMulNonneg : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
      have h1 := (hb k).1
      have h2 := hArithmeticFunctionBound k
      split_ifs with hpp
      · have h3 : ArithmeticFunction.vonMangoldt k ≤ Real.log k :=
          ArithmeticFunction.vonMangoldt_le_log
        have h4 : a k * Real.log k ≤ n * Real.log k := by nlinarith
        exact le_of_mul_le_mul_right h4 hLogEqMulNonneg
      · have h3 : ArithmeticFunction.vonMangoldt k = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        have h4 : a k * Real.log k ≤ 0 := by rw [h3] at h2; linarith
        have h5 : a k ≤ 0 := by
          by_contra hc
          push Not at hc
          have := mul_pos hc hLogEqMulNonneg
          linarith
        exact h5
  have hS : ∑ k ∈ Finset.Iic ⌊x⌋₊, a k ≤
      n * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) := by
    calc ∑ k ∈ Finset.Iic ⌊x⌋₊, a k ≤ ∑ k ∈ Finset.Iic ⌊x⌋₊, (if IsPrimePow k then n else 0) :=
          Finset.sum_le_sum hak
      _ = ∑ k ∈ (Finset.Iic ⌊x⌋₊).filter IsPrimePow, n := (Finset.sum_filter _ _).symm
      _ = n * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS0 : 0 ≤ ∑ k ∈ Finset.Iic ⌊x⌋₊, a k := Finset.sum_nonneg (fun k _ => ha k)
  have hcard := iicLeLog x hx hx'
  have isIntegralInProof_182 := logBound_204 x hx hx'
  have hByIdentity_270 : 0 ≤ StarIdentityConstantCoeffCondition x := by
    unfold StarIdentityConstantCoeffCondition
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    have : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
    positivity
  have hLogBound_39 : n * (3 / 2 * √x * Real.log x) ≤ 3 / 2 * √x * (l + n * Real.log x) := by
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3 / 2) hsq) hl]
  have hT' : 3 / 2 * √x * Real.log x ≤ n * (3 / 2 * √x * Real.log x) := by nlinarith
  have hSn : n * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) ≤
      n * (3 / 2 * √x * Real.log x) :=
    mul_le_mul_of_nonneg_left hcard (by linarith)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end VonMangoldtArithmeticFunctionTheory
end DeductionImpl
