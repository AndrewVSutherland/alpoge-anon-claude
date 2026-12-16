import P.ResidueGeometry.PrimeErrorTerms.PrimesErr

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairMemDomUpperData
open Arithmetic.E

theorem maxCondition_3 : MaxCondition_10 := by
  intro Q x w w' hQ hx hww
  exact ⟨hx.le.trans (zpow_le_zpow_right₀ hQ hww)⟩

theorem maxCondition_6 : MaxCondition_15 := by
  intro Q x y w w' hQ hx hy
  have hQ1Impl : (1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Impl).ne'
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ hAevalGtElim]
  exact mul_le_mul hx.le hy.le (abs_nonneg _) (zpow_nonneg (by linarith) _)

theorem maxCondition : MaxCondition_14 := by
  intro Q x y w w' hQ hx hy
  have hQ2Impl : (2:ℝ) ≤ Q := hQ.out
  have hQ1Impl : (1:ℝ) ≤ Q := by linarith
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Impl).ne'
  refine ⟨?_⟩
  have h1 : Q ^ w ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQ1Impl (le_max_left _ _)
  have h2 : Q ^ w' ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQ1Impl (le_max_right _ _)
  have h3 : Q ^ (max w w' + 1) = Q ^ (max w w') * Q := by rw [zpow_add₀ hAevalGtElim, zpow_one]
  have h4 : 0 ≤ Q ^ (max w w') := zpow_nonneg (by linarith) _
  have h5 : Q ^ (max w w') * 2 ≤ Q ^ (max w w') * Q := mul_le_mul_of_nonneg_left hQ2Impl h4
  have hx' := abs_le.mp (hx.le.trans h1)
  have hy' := abs_le.mp (hy.le.trans h2)
  rw [h3, abs_le]
  constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]

theorem absPowMulComm : CardConditionCondition_17 := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.le

theorem cardCondition_27 : CardCondition_41 := by
  intro Q x w hQ hx
  have hQ1Impl : (1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Impl).ne'
  refine ⟨?_⟩
  set m : ℤ := (w + 1) / 2 with hm
  have hwmImpl : w ≤ m + m := by omega
  have isMaximalInProof_12 : 0 ≤ Q ^ m := zpow_nonneg (by linarith) _
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  have h1 : x ≤ Q ^ m * Q ^ m := by
    calc x ≤ |x| := le_abs_self x
      _ ≤ Q ^ w := hx.le
      _ ≤ Q ^ (m + m) := zpow_le_zpow_right₀ hQ1Impl hwmImpl
      _ = Q ^ m * Q ^ m := zpow_add₀ hAevalGtElim m m
  calc √x ≤ √(Q ^ m * Q ^ m) := Real.sqrt_le_sqrt h1
    _ = Q ^ m := Real.sqrt_mul_self isMaximalInProof_12

theorem addLePow_253 (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem cardCondition_32 : CardCondition_34 := by
  intro Q k hQ
  have hQ2Impl : (2:ℝ) ≤ Q := hQ.out
  refine ⟨?_⟩
  rw [zpow_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
  calc (k:ℝ) ≤ 2 ^ k := by linarith [addLePow_253 k]
    _ ≤ Q ^ k := by gcongr

theorem cardCondition_30 : CardCondition_32 := by
  intro ι Q s f w k hQ hcard hf
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ).ne'
  have hAevalEqZero_2 : 0 ≤ Q ^ w := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).le
    _ = (s.card : ℝ) * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := mul_le_mul_of_nonneg_right hcard hAevalEqZero_2
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ hAevalGtElim, zpow_natCast]

end Arithmetic.E.PairMemDomUpperData
