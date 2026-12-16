module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MinDiscrCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

private lemma arithmeticFunctionMoebius_3 (f : ℤ[X]) (k : ℕ) (C ε : ℝ) (hC : 0 ≤ C)
    (h : ∀ d : ℕ, Squarefree d → (rootCountMod f (d ^ k) : ℝ) ≤ C * (d : ℝ) ^ ε) (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ) * rootCountMod f (d ^ k) / (d : ℝ) ^ k| ≤ C * (d : ℝ) ^ (-((k : ℝ) - ε)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_mul, zero_div, abs_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
  by_cases hsq : Squarefree d
  · have hDPos : (0 : ℝ) < d := by exact_mod_cast hd
    have hpowImpl : (0 : ℝ) < (d : ℝ) ^ k := by positivity
    rw [abs_div, abs_mul, abs_of_pos  hpowImpl, div_le_iff₀ hpowImpl]
    have hmuImpl : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := d)
      exact_mod_cast this
    have hρ : |(rootCountMod f (d ^ k)     : ℝ)| ≤ C * (d : ℝ) ^ ε := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact h d hsq
    have hsplit : C * (d : ℝ) ^ (-((k : ℝ) - ε)) * (d : ℝ) ^ k = C * (d : ℝ) ^ ε := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hDPos]
      congr 2; ring
    rw [hsplit]
    calc |(ArithmeticFunction.moebius d : ℝ)| * |(rootCountMod f (d ^ k) : ℝ)|
        ≤ 1 * |(rootCountMod f (d ^ k)     : ℝ)| := by gcongr
      _ ≤ C * (d : ℝ) ^ ε := by rw [one_mul]; exact hρ
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp only [Int.cast_zero, zero_mul, zero_div, abs_zero]
    positivity

theorem arithmeticFunctionMoebius_2 (hT : IocCondition_3) : SquarefreeIccCondition := by
  intro f k K M hk hM h Y hY
  set a : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) * rootCountMod f (d ^ k) / (d : ℝ) ^ k with mvPowerSeriesSlice
  set ε : ℝ := 1 / (M : ℝ) with hPowIdentity_24
  set s : ℝ := (k : ℝ) - ε with hs_defImpl
  have hValueEqZero_15 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have naturalInProof_41 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hε2 : ε ≤ 1 / 2 := by
    rw [hPowIdentity_24]; exact one_div_le_one_div_of_le (by norm_num) naturalInProof_41
  have hLe_89 : 1 + 1 / ((2 : ℕ) : ℝ) ≤ s := by
    rw [hs_defImpl]; push_cast; linarith
  have hs1 : 1 < s := by rw [hs_defImpl]; linarith
  have hC : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hbound : ∀ d, |a d| ≤ (K : ℝ) * (d : ℝ) ^ (-s) := fun d => arithmeticFunctionMoebius_3 f k K ε hC h d
  have hg : Summable (fun d : ℕ => (K : ℝ) * (d : ℝ) ^ (-s)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left (K : ℝ)
  have ha : Summable a := hg.of_norm_bounded (fun d => by rw [Real.norm_eq_abs]; exact hbound d)
  have evalEvalInProof_14 := hT 2 s (by norm_num) hLe_89
  have ha0 : a 0 = 0 := by simp [mvPowerSeriesSlice]
  have nonnegativeLeMax : ∑ d ∈ Finset.Icc 1 Y, a d = ∑ d ∈ Finset.range (Y + 1), a d := by
    apply Finset.sum_subset
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      simp only [Finset.mem_range]; omega
    · intro d hd hnd
      have : d = 0 := by
        simp only [Finset.mem_range] at hd
        simp only [Finset.mem_Icc, not_and_or] at hnd
        omega
      rw [this, ha0]
  have htail : powerFreeDensity f k - ∑ d ∈ Finset.Icc 1 Y, a d = ∑' n, a (n + (Y + 1)) := by
    rw [nonnegativeLeMax, powerFreeDensity, ← ha.sum_add_tsum_nat_add (Y + 1)]
    ring
  have hgs : Summable (fun n => (K : ℝ) * ((n + (Y + 1) : ℕ) : ℝ) ^ (-s)) :=
    (summable_nat_add_iff (f := fun d : ℕ => (K : ℝ) * (d : ℝ) ^ (-s)) (Y + 1)).mpr hg
  have hns : Summable (fun n => ‖a (n + (Y + 1))‖) :=
    hgs.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hbound _)
  have hrange : ∀ N, ∑ n ∈ Finset.range N, ‖a (n + (Y + 1))‖ ≤
      (K : ℝ) * (((2 : ℕ) : ℝ) * (Y : ℝ) ^ (1 - s)) := by
    intro N
    calc ∑ n ∈ Finset.range N, ‖a (n + (Y + 1))‖
        ≤ ∑ n ∈ Finset.range N, (K : ℝ) * ((n + (Y + 1) : ℕ) : ℝ) ^ (-s) :=
          Finset.sum_le_sum (fun n _ => by rw [Real.norm_eq_abs]; exact hbound _)
      _ = (K : ℝ) * ∑ d ∈ Finset.Ioc Y (Y + N), (d : ℝ) ^ (-s) := by
          rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          have : Y + N + 1 - (Y + 1) = N := by omega
          rw [this]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [add_comm n (Y + 1)]
      _ ≤ (K : ℝ) * (((2 : ℕ) : ℝ) * (Y : ℝ) ^ (1 - s)) := mul_le_mul_of_nonneg_left (evalEvalInProof_14 Y (Y + N) hY) hC
  have hexpImpl : (1 : ℝ) - s = 1 + 1 / (M : ℝ) - k := by rw [hs_defImpl, hPowIdentity_24]; ring
  calc |powerFreeDensity f k - ∑ d ∈ Finset.Icc 1 Y, a d|
      = ‖∑' n, a (n + (Y + 1))‖ := by rw [htail, Real.norm_eq_abs]
    _ ≤ ∑' n, ‖a (n + (Y + 1))‖ := norm_tsum_le_tsum_norm hns
    _ ≤ (K : ℝ) * (((2 : ℕ) : ℝ) * (Y : ℝ) ^ (1 - s)) := Real.tsum_le_of_sum_range_le (fun n => norm_nonneg _) hrange
    _ = 2 * (K : ℝ) * (Y : ℝ) ^ (1 + 1 / (M : ℝ) - k) := by rw [hexpImpl]; push_cast; ring

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
