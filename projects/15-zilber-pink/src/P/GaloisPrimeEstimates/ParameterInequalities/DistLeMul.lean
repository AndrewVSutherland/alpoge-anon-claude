module
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import Mathlib.Analysis.Complex.ExponentialBounds

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem logLeSqrt_4 {S : ℝ} (hS : 100 ≤ S) : Real.log S ≤ 3 / 4 * Real.sqrt S := by
  have hS0 : 0 < S := by linarith
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0.le
  have hx : 0 ≤ 3 / 4 * Real.sqrt S := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hx 4
  rw [Real.log_le_iff_le_exp hS0]
  refine le_trans ?_ h1
  have h4 : (3 / 4 * Real.sqrt S) ^ 4 = 81 / 256 * S ^ 2 := by
    rw [mul_pow, show Real.sqrt S ^ 4 = (Real.sqrt S ^ 2) ^ 2 by ring, hsq]; norm_num
  have zModCastHom_3 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4, zModCastHom_3, le_div_iff₀ (by norm_num)]
  nlinarith

theorem sqrtBound_41 {S : ℝ} (hS : 100 ≤ S) : 10 ≤ Real.sqrt S := by
  rw [show (10 : ℝ) = Real.sqrt 100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt hS

theorem oneLeLog_27 {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν) (hPowBound_82 : ν ≤ S ^ 2) :
    1 ≤ 1 + Real.log (ν * S) ∧ 1 + Real.log (ν * S) ≤ 47 / 20 * Real.sqrt S := by
  have hS0 : 0 < S := by linarith
  have hMulIdentity_207 : 0 < ν * S := by positivity
  have h1 : 1 ≤ ν * S := by nlinarith
  refine ⟨by linarith [Real.log_nonneg h1], ?_⟩
  have h3 : Real.log (ν * S) ≤ Real.log (S ^ 3) :=
    Real.log_le_log hMulIdentity_207 (by nlinarith)
  rw [Real.log_pow] at h3
  have := logLeSqrt_4 hS
  have := sqrtBound_41 hS
  push_cast at h3
  nlinarith

theorem sqrtLePow_2 {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν) (hPowBound_82 : ν ≤ S ^ 2) :
    20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := by
  obtain ⟨hL1Impl, hL⟩ := oneLeLog_27 hS hν hPowBound_82
  have hs := sqrtBound_41 hS
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt (by linarith)
  have hu : 0 ≤ Real.sqrt S - 10 := by linarith
  have hc0 : 0 ≤ Real.sqrt S ^ 2 / 20 - 1 / 10 := by nlinarith
  have hLc : 1 + Real.log (ν * S) ≤ (Real.sqrt S ^ 2 / 20 - 1 / 10) ^ 2 := by
    nlinarith [mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hu,
      mul_nonneg (mul_nonneg hu hu) (mul_nonneg hu hu)]
  have ht : Real.sqrt (1 + Real.log (ν * S)) ≤ S / 20 - 1 / 10 := by
    calc Real.sqrt (1 + Real.log (ν * S)) ≤ Real.sqrt ((Real.sqrt S ^ 2 / 20 - 1 / 10) ^ 2) :=
          Real.sqrt_le_sqrt hLc
      _ = Real.sqrt S ^ 2 / 20 - 1 / 10 := Real.sqrt_sq hc0
      _ = S / 20 - 1 / 10 := by rw [hsq]
  have ht0Impl : 0 ≤ Real.sqrt (1 + Real.log (ν * S)) := Real.sqrt_nonneg _
  have h1 : ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 2 * Real.sqrt (1 + Real.log (ν * S)) :=
    mul_le_mul_of_nonneg_right hPowBound_82 ht0Impl
  have h2 : S ^ 2 * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 2 * (S / 20 - 1 / 10) :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  nlinarith

theorem powBoundInProof_910 {y : ℝ} (hy : 1 ≤ y) {k : ℕ} (hk : 1 + Real.log y ≤ k) : 100 * y ^ 4 ≤ (100 : ℝ) ^ k := by
  have hy0 : 0 < y := by linarith
  have hMap_7 : Real.exp 4 ≤ 100 := by
    have h := Real.exp_one_lt_d9
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := by gcongr
      _ ≤ 100 := by norm_num
  have hk1Impl : 1 ≤ k := by
    have := Real.log_nonneg hy
    exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : Real.log y ≤ m := by push_cast at hk; linarith
  have hy4Impl : y ^ 4 = Real.exp (4 * Real.log y) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hy0]
  have h1 : Real.exp (4 * Real.log y) ≤ Real.exp (4 * m) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (4 * m) = Real.exp 4 ^ m := by rw [mul_comm, Real.exp_nat_mul]
  have h3 : Real.exp 4 ^ m ≤ (100 : ℝ) ^ m := by gcongr
  rw [pow_succ (100 : ℝ) m, hy4Impl]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 100 by norm_num) m]

theorem distLeMul_20 {L : Type} [CompleteRankLattice L] {x : L2Filtration L} (hx : IntegrableDoubleFactorialCondition x) {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν)
    (hPowBound_82 : ν ≤ S ^ 2) (hn : radius x ≤ ν) :
    dist x (x.truncate (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤ 1 / (3 * S) := by
  obtain ⟨hL1Impl, hL⟩ := oneLeLog_27 hS hν hPowBound_82
  have hs := sqrtBound_41 hS
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt (by linarith)
  have hS0 : 0 < S := by linarith
  have hy1 : 1 ≤ ν * S := by nlinarith
  obtain ⟨k, hk1Impl, hKStrictBound, hLogInProof_7⟩ : ∃ k : ℕ, 1 ≤ k ∧ 1 + Real.log (ν * S) ≤ k ∧ (k : ℝ) ≤ 1 + Real.log (ν * S) + 1 :=
    ⟨⌈1 + Real.log (ν * S)⌉₊, Nat.one_le_iff_ne_zero.2 (by intro h; rw [Nat.ceil_eq_zero] at h; linarith),
      Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le⟩
  have hyk := powBoundInProof_910 hy1 hKStrictBound
  generalize hLdef : 1 + Real.log (ν * S) = Λ at hL1Impl hL hKStrictBound hLogInProof_7 ⊢
  have hSquarefreeIdentity_2 : Real.sqrt Λ ^ 2 = Λ := Real.sq_sqrt (by linarith)
  have eNNRealOfReal_9 : 1 ≤ Real.sqrt Λ := by have := Real.sqrt_le_sqrt hL1Impl; rwa [Real.sqrt_one] at this
  have ha0 : 0 < 20 * ν * Real.sqrt Λ := by positivity
  have ha2Impl : (20 * ν * Real.sqrt Λ) ^ 2 = 400 * ν ^ 2 * Λ := by rw [mul_pow, mul_pow, hSquarefreeIdentity_2]; ring
  generalize ha : 20 * ν * Real.sqrt Λ = a at ha0 ha2Impl ⊢
  have haaImpl : ((a.toNNReal : ℝ≥0) : ℝ) = a := Real.coe_toNNReal _ ha0.le
  have hBMembershipEqLtOfLtOfLe : 0 < a.toNNReal := Real.toNNReal_pos.2 ha0
  have h := hx.distIdentity_15 hn hBMembershipEqLtOfLtOfLe hk1Impl
  rw [haaImpl] at h
  have hq : 2 * k * ν ^ 2 / a ^ 2 ≤ 1 / 100 := by
    rw [ha2Impl, div_le_iff₀ (by positivity)]; nlinarith
  have hq0Impl : 0 ≤ 2 * k * ν ^ 2 / a ^ 2 := by positivity
  have hr : a ^ 2 * (2 * k * ν ^ 2 / a ^ 2) ^ k ≤ a ^ 2 * (1 / 100) ^ k := by gcongr
  have hrk : (1 / 100 : ℝ) ^ k * (100 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hr0 : 0 ≤ (1 / 100 : ℝ) ^ k := by positivity
  have e1 : (1 / 100 : ℝ) ^ k * (100 * (ν * S) ^ 4) ≤ 1 := by
    calc (1 / 100 : ℝ) ^ k * (100 * (ν * S) ^ 4) ≤ (1 / 100 : ℝ) ^ k * (100 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hyk hr0
      _ = 1 := hrk
  have e2 : 36 * Λ ≤ ν ^ 2 * S ^ 2 := by
    have pointsInProof_13 : 36 * Λ ≤ 85 * Real.sqrt S := by linarith
    have hEquivIdentity : 85 * Real.sqrt S ≤ S ^ 2 := by nlinarith
    have onePoint_34 : 1 ≤ ν ^ 2 := by nlinarith
    have : S ^ 2 ≤ ν ^ 2 * S ^ 2 := le_mul_of_one_le_left (by positivity) onePoint_34
    linarith
  have hkeyImpl : a ^ 2 * (1 / 100) ^ k * (9 * S ^ 2) ≤ 1 := by
    rw [ha2Impl]
    calc 400 * ν ^ 2 * Λ * (1 / 100 : ℝ) ^ k * (9 * S ^ 2)
        = (100 * (1 / 100 : ℝ) ^ k * ν ^ 2 * S ^ 2) * (36 * Λ) := by ring
      _ ≤ (100 * (1 / 100 : ℝ) ^ k * ν ^ 2 * S ^ 2) * (ν ^ 2 * S ^ 2) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = (1 / 100 : ℝ) ^ k * (100 * (ν * S) ^ 4) := by ring
      _ ≤ 1 := e1
  have hD2Impl : dist x (x.truncate a.toNNReal) ^ 2 * (9 * S ^ 2) ≤ 1 := by
    have h9Impl : (0 : ℝ) ≤ 9 * S ^ 2 := by positivity
    calc dist x (x.truncate a.toNNReal) ^ 2 * (9 * S ^ 2) ≤ a ^ 2 * (1 / 100) ^ k * (9 * S ^ 2) :=
          mul_le_mul_of_nonneg_right (h.trans hr) h9Impl
      _ ≤ 1 := hkeyImpl
  have hfin : dist x (x.truncate a.toNNReal) ^ 2 ≤ (1 / (3 * S)) ^ 2 := by
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have hc : 0 ≤ 1 / (3 * S) := by positivity
  calc dist x (x.truncate a.toNNReal) = Real.sqrt (dist x (x.truncate a.toNNReal) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt ((1 / (3 * S)) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = 1 / (3 * S) := Real.sqrt_sq hc

end ZeroFreeHalfPlane
