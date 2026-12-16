module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory

structure Base (T h Y carrierInProof_13 Θ η s c K : ℝ) (n : ℕ) : Prop where
  tEqLeSelfPowLe : 100 ≤ T
  hSEqPow : s = T ^ (1 / 100000 : ℝ)
  hPowLeH : T ^ 100 ≤ h
  hMulLeY : h * T ≤ Y
  hLe_20 : 100 ≤ carrierInProof_13
  hLe_14 : carrierInProof_13 ≤ Θ
  hPowLeS_4 : Θ ^ 100 ≤ s
  cn : c * Real.log (h * T) ≤ n
  oneLeMulOfOneLeOfOneLe : n * Real.log Y ≤ carrierInProof_13
  hPowLeC : 4 * K ^ 2 + 100 ≤ c
  hOneLeK : 1 ≤ K
  hNBound : 2 ≤ n
  hValuePos_2 : 0 < η
  hPowLeOne_2 : η * carrierInProof_13 ^ 100 ≤ 1
  hPowBound_58 : T ^ (-(1 / 2 : ℝ)) ≤ η

namespace Base

variable {T h Y carrierInProof_13 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y carrierInProof_13 Θ η s c K n)
include b

theorem tPosInProof : 0 < T := by linarith [b.tEqLeSelfPowLe]

theorem oneLeH : 1 ≤ h := by
  have := b.tEqLeSelfPowLe
  have h1 : (1 : ℝ) ≤ T ^ 100 := one_le_pow₀ (by linarith)
  linarith [b.hPowLeH]

theorem tLeH : T ≤ h :=
  le_trans (le_self_pow₀ (by linarith [b.tEqLeSelfPowLe]) (by norm_num)) b.hPowLeH

theorem oneLeLog_17 : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le b.tPosInProof]; linarith [Real.exp_one_lt_d9, b.tEqLeSelfPowLe]

theorem mulPos_4 : 0 < h * T := mul_pos (by linarith [b.oneLeH]) b.tPosInProof

theorem logBound_22 : Real.log T ≤ Real.log (h * T) :=
  Real.log_le_log b.tPosInProof (by nlinarith [b.oneLeH, b.tEqLeSelfPowLe])

theorem logBound_63 : Real.log h ≤ Real.log (h * T) :=
  Real.log_le_log (by linarith [b.oneLeH]) (by nlinarith [b.oneLeH, b.tEqLeSelfPowLe])

theorem logBound_284 : Real.log (h * T) ≤ Real.log Y := Real.log_le_log b.mulPos_4 b.hMulLeY

theorem kLeC : K ≤ c := by nlinarith [b.hPowLeC, b.hOneLeK]

theorem cBound_35 : 100 ≤ c := by nlinarith [b.hPowLeC]

theorem logLeN_8 : c * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_left b.logBound_22 (by linarith [b.cBound_35])) b.cn

theorem addBound_6 : (n : ℝ) ≤ carrierInProof_13 := by
  have h1 : 1 ≤ Real.log Y := le_trans b.oneLeLog_17 (b.logBound_22.trans b.logBound_284)
  nlinarith [b.oneLeMulOfOneLeOfOneLe, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

theorem logLeN_11 : Real.log (h * T) ≤ n := by
  have h1 : 1 ≤ Real.log (h * T) := b.oneLeLog_17.trans b.logBound_22
  nlinarith [b.cn, b.cBound_35, mul_le_mul_of_nonneg_right b.cBound_35 (by linarith : (0 : ℝ) ≤ Real.log (h * T))]

theorem addBound_15 : c ≤ carrierInProof_13 := by
  have h1 : 1 ≤ Real.log (h * T) := b.oneLeLog_17.trans b.logBound_22
  nlinarith [b.cn, b.addBound_6, mul_le_mul_of_nonneg_left h1 (by linarith [b.cBound_35] : (0 : ℝ) ≤ c)]

theorem logLeN_7 : 100 * Real.log T ≤ n := by
  nlinarith [b.logLeN_8, mul_le_mul_of_nonneg_right b.cBound_35 (by linarith [b.oneLeLog_17] : (0 : ℝ) ≤ Real.log T)]

theorem logLeN_2 : K * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_right b.kLeC (by linarith [b.oneLeLog_17])) b.logLeN_8

theorem logBound_211 : Real.log T ≤ carrierInProof_13 := by nlinarith [b.logLeN_7, b.addBound_6, b.oneLeLog_17]

theorem logBound_214 : Real.log (h * T) ≤ carrierInProof_13 := b.logLeN_11.trans b.addBound_6

theorem leTransLe : 100 ≤ Θ := le_trans b.hLe_20 b.hLe_14

theorem powLeS_6 {k : ℕ} (hk : k ≤ 100) : Θ ^ k ≤ s :=
  le_trans (pow_le_pow_right₀ (by linarith [b.leTransLe]) hk) b.hPowLeS_4

theorem sBound_17 : 100 ≤ s := le_trans b.leTransLe ((pow_one Θ).symm.le.trans (b.powLeS_6 (by norm_num)))

theorem powMemMul_5 (k : ℕ) : s ^ k = T ^ ((k : ℝ) * (1 / 100000)) := by
  rw [b.hSEqPow, ← Real.rpow_natCast, ← Real.rpow_mul b.tPosInProof.le, mul_comm]

theorem mulLePow_81 {k : ℕ} (hk : 2 ≤ k) : 100 * s ≤ s ^ k := by
  have := b.sBound_17
  calc 100 * s ≤ s * s := by nlinarith
    _ = s ^ 2 := by ring
    _ ≤ s ^ k := pow_le_pow_right₀ (by linarith) hk

theorem sLePow_4 {k : ℕ} (hk : 1 ≤ k) : s ≤ s ^ k := le_self_pow₀ (by linarith [b.sBound_17]) (by omega)

theorem redDataEq : T = s ^ 100000 := by rw [b.powMemMul_5]; norm_num

theorem sLeT : s ≤ T := by rw [b.redDataEq]; exact b.sLePow_4 (by norm_num)

theorem powBoundInProof_127 {a : ℝ} {m : ℕ} (ha : a * Real.log T ≤ m * Real.log 2) : T ^ a ≤ (2 : ℝ) ^ m := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos b.tPosInProof a) (by positivity), Real.log_rpow b.tPosInProof,
    Real.log_pow]
  exact ha

theorem powBoundInProof_662 {k : ℕ} (hk : (k : ℝ) ≤ c) : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
  rw [← Real.rpow_natCast]
  refine b.powBoundInProof_127 ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  nlinarith [b.logLeN_8, mul_le_mul_of_nonneg_right hk (by linarith [b.oneLeLog_17] : (0 : ℝ) ≤ Real.log T),
    mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)]

end Base

namespace Base

variable {T h Y carrierInProof_13 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y carrierInProof_13 Θ η s c K n)
include b

theorem kBound_4 : K ≤ Θ := b.kLeC.trans (b.addBound_15.trans b.hLe_14)

theorem powIdentity_1117 : T ^ (-(1 / 2 : ℝ)) = (s ^ 50000)⁻¹ := by
  rw [Real.rpow_neg b.tPosInProof.le, b.powMemMul_5]; norm_num

theorem powLeSqrt_10 : (s ^ 25000)⁻¹ ≤ Real.sqrt η := by
  have h1 : ((s ^ 25000)⁻¹) ^ 2 ≤ η := by
    have := b.hPowBound_58
    rw [b.powIdentity_1117] at this
    calc ((s ^ 25000)⁻¹) ^ 2 = (s ^ 50000)⁻¹ := by rw [inv_pow, ← pow_mul]
      _ ≤ η := this
  calc (s ^ 25000)⁻¹ = Real.sqrt (((s ^ 25000)⁻¹) ^ 2) := by
        rw [Real.sqrt_sq (by have := b.sBound_17; positivity)]
    _ ≤ Real.sqrt η := Real.sqrt_le_sqrt h1

theorem oneBound_441 : η ≤ 1 := by
  have h1 : (1 : ℝ) ≤ carrierInProof_13 ^ 100 := one_le_pow₀ (by linarith [b.hLe_20])
  nlinarith [b.hPowLeOne_2, b.hValuePos_2]

theorem sqrtBound_67 : η ≤ Real.sqrt η := by
  have h := b.oneBound_441
  have h0 := b.hValuePos_2
  calc η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
    _ ≤ Real.sqrt η * 1 := by
        gcongr
        exact Real.sqrt_le_one.mpr h
    _ = Real.sqrt η := mul_one _

theorem powLeSqrt_2 {x : ℝ} (hx : x ≤ K * Θ ^ 2) : x * T ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt η / 100 := by
  rw [b.powIdentity_1117]
  have hs := b.sBound_17
  have hΘ := b.leTransLe
  have hK := b.kBound_4
  have h1 : 100 * (K * Θ ^ 2) ≤ s ^ 25000 := by
    calc 100 * (K * Θ ^ 2) ≤ Θ * (Θ * Θ ^ 2) := by
          have hK0 : 0 ≤ K := by linarith [b.hOneLeK]
          have h2 : 0 ≤ Θ ^ 2 := sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right hK h2, mul_nonneg hK0 h2]
      _ = Θ ^ 4 := by ring
      _ ≤ s := b.powLeS_6 (by norm_num)
      _ ≤ s ^ 25000 := b.sLePow_4 (by norm_num)
  have hpos : 0 < s ^ 25000 := by positivity
  have e : (s ^ 50000)⁻¹ = (s ^ 25000)⁻¹ * (s ^ 25000)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  rw [e]
  have hsq := b.powLeSqrt_10
  have hinv : 0 ≤ (s ^ 25000)⁻¹ := by positivity
  by_cases hx0 : x ≤ 0
  · have : x * ((s ^ 25000)⁻¹ * (s ^ 25000)⁻¹) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (by positivity)
    have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
    linarith
  push_neg at hx0
  have h2 : x * (s ^ 25000)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
  calc x * ((s ^ 25000)⁻¹ * (s ^ 25000)⁻¹) = (x * (s ^ 25000)⁻¹) * (s ^ 25000)⁻¹ := by ring
    _ ≤ (1 / 100) * Real.sqrt η := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem mulLeSqrt_2 : K * η * carrierInProof_13 ≤ Real.sqrt η / 100 := by
  have h0 := b.hValuePos_2
  have cardInProof_129 := b.hLe_20
  have hK : K ≤ carrierInProof_13 := b.kLeC.trans b.addBound_15
  have hq : Real.sqrt η * carrierInProof_13 ^ 50 ≤ 1 := by
    have h1 : (Real.sqrt η * carrierInProof_13 ^ 50) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt h0.le, ← pow_mul]; exact b.hPowLeOne_2
    nlinarith [sq_nonneg (Real.sqrt η * carrierInProof_13 ^ 50 - 1), Real.sqrt_nonneg η, pow_pos (by linarith : (0:ℝ) < carrierInProof_13) 50]
  have h3 : 100 * K * carrierInProof_13 ≤ carrierInProof_13 ^ 50 := by
    calc 100 * K * carrierInProof_13 ≤ carrierInProof_13 * carrierInProof_13 * carrierInProof_13 := by
          have hK0 : 0 ≤ K := by linarith [b.hOneLeK]
          nlinarith [mul_le_mul cardInProof_129 hK (by linarith) (by linarith)]
      _ = carrierInProof_13 ^ 3 := by ring
      _ ≤ carrierInProof_13 ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hsq : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have e : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
  have h4 : 100 * K * carrierInProof_13 * Real.sqrt η ≤ 1 := by nlinarith
  calc K * η * carrierInProof_13 = (100 * K * carrierInProof_13 * Real.sqrt η) * Real.sqrt η / 100 := by linear_combination (K * carrierInProof_13) * e
    _ ≤ 1 * Real.sqrt η / 100 := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem mulLeSqrt {intermediateFieldIndepConditionMap e : ℝ} (h9Impl : Θ ^ 100 * intermediateFieldIndepConditionMap ≤ η) (he : e ≤ intermediateFieldIndepConditionMap) (he0 : 0 ≤ e) : K * e ≤ Real.sqrt η / 100 := by
  have hK := b.kBound_4
  have hΘ := b.leTransLe
  have h1 : 100 * K ≤ Θ ^ 100 := by
    calc 100 * K ≤ Θ * Θ := by nlinarith [b.hOneLeK]
      _ = Θ ^ 2 := by ring
      _ ≤ Θ ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : 100 * K * e ≤ η := by
    calc 100 * K * e ≤ Θ ^ 100 * intermediateFieldIndepConditionMap := mul_le_mul h1 he he0 (by positivity)
      _ ≤ η := h9Impl
  linarith [b.sqrtBound_67]

theorem powBoundInProof_313 : T⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [b.tEqLeSelfPowLe]) (by norm_num)

end Base

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory
