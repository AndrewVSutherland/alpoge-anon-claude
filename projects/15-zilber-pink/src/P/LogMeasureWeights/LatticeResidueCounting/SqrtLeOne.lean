module
public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace PowLeNamesEtaSideData

private lemma binEntropyLeSqrt_3 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.binEntropy x ≤ 2 * Real.sqrt x + x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ x = r ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, (Real.sq_sqrt h0).symm⟩
  rw [Real.sqrt_sq hr.le]
  have hy : 0 < 1 - r ^ 2 := by linarith
  have ha : r * -Real.log r ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at h
    have h' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    nlinarith [mul_le_mul_of_nonneg_left h hr.le]
  have hb : (1 - r ^ 2) * -Real.log (1 - r ^ 2) ≤ r ^ 2 := by
    have h := Real.one_sub_inv_le_log_of_pos hy
    have h' : (1 - r ^ 2) * (1 - r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
    nlinarith [mul_le_mul_of_nonneg_left h hy.le]
  have hc : r ^ 2 * -Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2 * r)]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  linarith

private lemma powIdentity_149 {S : ℝ} (hS : S ≠ 0) (a b : ℕ) : S ^ a * S⁻¹ ^ (b + a) = S⁻¹ ^ b := by
  rw [pow_add, mul_comm (S⁻¹ ^ b), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hS, one_pow, one_mul]

private lemma powIdentity_883 {S : ℝ} (hS : S ≠ 0) (a b : ℕ) : S ^ (b + a) * S⁻¹ ^ a = S ^ b := by
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hS, one_pow, mul_one]


def rangeBound (Y : ℕ) (S : ℝ) : ℕ := ⌊(Y : ℝ) * S⁻¹ ^ 200⌋₊

def rangeInProof_2 (P n N' : ℕ) : ℝ := 2 * (P : ℝ) ^ n / N'

def injectiveEqCard (S : ℝ) (P n N' : ℕ) : ℝ :=
  8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * rangeInProof_2 P n N') + 4 * rangeInProof_2 P n N' * (n * Real.log P))

def primesENNReal (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  4 * rangeInProof_2 P n N' + 4 * (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') + 16 * (rangeBound Y S : ℝ) / Y

def sqrtPrimesENNReal (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  2 * Real.sqrt (3 * primesENNReal S P n Y N' ^ ((3 : ℝ) / 4) + primesENNReal S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2))

def sqrtLeOne (S : ℝ) (k : ℕ) : ℝ := 10 * S ^ 2 * ((k : ℝ)⁻¹ + (k : ℝ)⁻¹)

set_option maxHeartbeats 800000 in
theorem logBound_156 {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (ht : S ^ 300 ≤ t) (hk : S ^ 300 ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ 300 ≤ Y) (hPY : Y < P) (realInProof_144 : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N') (hlq : Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * N')) + 1 ≤ S) ∧
    (1 ≤ rangeBound Y S ∧ rangeBound Y S ≤ P ∧ rangeBound Y S ≤ Y ∧ P ≤ Y + rangeBound Y S ∧ 4 * rangeBound Y S + k ≤ P ∧
      (P : ℝ) - Y ≤ S⁻¹ ^ 30 * rangeBound Y S) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ k ≤ rangeBound Y S ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ rangeInProof_2 P n N' ∧ rangeInProof_2 P n N' ≤ 1 / 8 ∧ rangeInProof_2 P n N' ≤ S⁻¹ ^ 20 ∧
      0 ≤ primesENNReal S P n Y N' ∧ primesENNReal S P n Y N' ≤ 1) ∧
    (injectiveEqCard S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * sqrtPrimesENNReal S P n Y N' + sqrtLeOne S k ≤ (S⁻¹ ^ 30) ^ 2 ∧ (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + S⁻¹ ^ 30 + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / rangeBound Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / rangeBound Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at realInProof_144 ⊢
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have factInProof_2 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [← hu]; exact powIdentity_149 hS0.ne' a b
  have keyImpl : ∀ a b : ℕ, S ^ (b + a) * u ^ a = S ^ b := fun a b => by
    rw [← hu]; exact powIdentity_883 hS0.ne' a b
  have eSImpl_2 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have hupImpl : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hPlaceIdentity_3 : ∀ m : ℕ, u ^ m ≤ 1 := fun m => pow_le_one₀ hu0.le (by linarith)
  have hsmImpl : ∀ m d : ℕ, u ^ (m + d) ≤ u ^ m * (1 / 100) ^ d := fun m d => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 d) (pow_nonneg hu0.le m)
  have extInProof_4 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have hk1Impl : (1 : ℝ) ≤ k := by linarith
  have ht1Impl : 1 ≤ t := by linarith
  have zeroLeCardDistinct : S ^ 600 ≤ (k : ℝ) * t := by
    have e : S ^ 600 = S ^ 300 * S ^ 300 := by rw [← pow_add]
    rw [e]
    exact mul_le_mul hk ht (by positivity) (by positivity)
  have hValuationEqBy_4 : (k : ℝ) ^ 4 * S ^ 1000 ≤ Y := by
    have e1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) ht1Impl) 4
    have e2 : S ^ 1000 ≤ ((k : ℝ) * t) ^ 296 :=
      calc S ^ 1000 ≤ S ^ (600 * 296) := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 600) ^ 296 := pow_mul S 600 296
        _ ≤ ((k : ℝ) * t) ^ 296 := pow_le_pow_left₀ (by positivity) zeroLeCardDistinct 296
    calc (k : ℝ) ^ 4 * S ^ 1000 ≤ ((k : ℝ) * t) ^ 4 * ((k : ℝ) * t) ^ 296 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((k : ℝ) * t) ^ 300 := by rw [← pow_add]
      _ ≤ Y := hY
  have hPowLeT_2 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk1Impl (by norm_num)
  have hPowEqOneLePow_67 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1Impl
  have hPowEqLeSelfPow_39 : S ≤ S ^ 1000 := le_self_pow₀ hS1 (by norm_num)
  have hPowEqLeTrans_46 : S ^ 1000 ≤ Y := le_trans (le_mul_of_one_le_left (by positivity) hPowEqOneLePow_67) hValuationEqBy_4
  have hY0Impl : (0 : ℝ) < Y := by linarith
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := by linarith
  have hKeyIdentity : 100 * (k : ℝ) ≤ Y := by
    have := mul_le_mul hPowLeT_2 (show (100 : ℝ) ≤ S ^ 1000 by linarith) (by norm_num) (by positivity)
    linarith
  have hh : (k : ℝ) ^ 4 * S ^ 800 ≤ Y * u ^ 200 := by
    have e2 : S ^ 1000 * u ^ 200 = S ^ 800 := keyImpl 200 800
    calc (k : ℝ) ^ 4 * S ^ 800 = (k : ℝ) ^ 4 * S ^ 1000 * u ^ 200 := by rw [mul_assoc, e2]
      _ ≤ Y * u ^ 200 := mul_le_mul_of_nonneg_right hValuationEqBy_4 (pow_nonneg hu0.le 200)
  have hPowEqLeTrans_67 : (100 : ℝ) ≤ S ^ 800 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
  have hPowIdentity_275 : (k : ℝ) ^ 4 * 100 ≤ (k : ℝ) ^ 4 * S ^ 800 :=
    mul_le_mul_of_nonneg_left hPowEqLeTrans_67 (by positivity)
  have hh2Impl : (100 : ℝ) ≤ Y * u ^ 200 := by linarith
  have hPowEqBy_685 : (100 : ℝ) ≤ Y * u ^ 230 := by
    have e : S ^ 1000 * u ^ 230 = S ^ 770 := keyImpl 230 770
    have e2 : (100 : ℝ) ≤ S ^ 770 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
    have e3Impl := mul_le_mul_of_nonneg_right hPowEqLeTrans_46 (pow_nonneg hu0.le 230)
    linarith
  have hH : (rangeBound Y S : ℝ) ≤ Y * u ^ 200 := by
    rw [← hu]; exact Nat.floor_le (by positivity)
  have hHImpl : Y * u ^ 200 < (rangeBound Y S : ℝ) + 1 := by
    rw [← hu]; exact Nat.lt_floor_add_one _
  have expInProof_149 : (1 : ℝ) ≤ rangeBound Y S := by linarith
  have hLinearMapEqInfEqRight : (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * rangeBound Y S := by linarith
  have hAevalEqZero_4 : (rangeBound Y S : ℝ) ≤ Y := le_trans hH (mul_le_of_le_one_right hY0Impl.le (hPlaceIdentity_3 200))
  have hPowEqKey : S ^ 800 * u ^ 800 = 1 := by have := key 800 0; rwa [zero_add, pow_zero] at this
  have hPowEqMulAssoc_3 : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, hPowEqKey, mul_one]
  have hMulLeMulOfNonnegRightIdentity_16 := mul_le_mul_of_nonneg_right hLinearMapEqInfEqRight (pow_nonneg hu0.le 800)
  have hYBound : (Y : ℝ) < P := by exact_mod_cast hPY
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [hPlaceIdentity_3 300]) hY0Impl.le
    linarith
  have hExpEqLogLeIffLeExp : (1 : ℝ) ≤ 2 * Y := by linarith
  have hq0Impl : (0 : ℝ) < (Y : ℝ) * N' := lt_of_lt_of_le (pow_pos (by linarith) _) hq
  have hl2Impl : 1 ≤ Real.log (2 * Y) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hln : ((n : ℝ) + 6) * Real.log (2 * Y) ≤ S / 2 := by
    have := Real.log_le_log (pow_pos (by linarith) (n + 6)) hq
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hn : (n : ℝ) + 6 ≤ S / 2 := by
    have := mul_le_mul_of_nonneg_left hl2Impl (by positivity : (0 : ℝ) ≤ n + 6)
    linarith
  have hnPImpl : (n : ℝ) * Real.log P ≤ S / 2 := by
    have e := mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hP2) (Nat.cast_nonneg n)
    have e2 : 0 ≤ Real.log (2 * Y) := by linarith
    linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq
    rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' hY0Impl
  have hPowEqLeTrans_19 : (1 : ℝ) ≤ (Y : ℝ) ^ 5 := one_le_pow₀ hHahnSeriesIdentity
  have hPowEqBy_107 : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    have := le_self_pow₀ hHahnSeriesIdentity (show 5 ≠ 0 by norm_num); linarith
  have hMDivisibility : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have hPowEqOneLePow_42 : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ hExpEqLogLeIffLeExp
  have hSumMemRange : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have hN' : (2 * (Y : ℝ)) ^ n ≤ N' := le_trans (le_mul_of_one_le_right (by positivity) hMDivisibility) hN
  have hPowEqLeTrans_62 : 64 * (Y : ℝ) ^ 5 ≤ N' := le_trans (le_mul_of_one_le_left (by positivity) hPowEqOneLePow_42) hN
  have inlInr : (0 : ℝ) < N' := by linarith
  have hYLePow : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by have := key 1000 0; rwa [zero_add, pow_zero] at this
    have := mul_le_mul_of_nonneg_right hPowEqLeTrans_46 (pow_nonneg hu0.le 1000)
    linarith
  have hPowIdentity_60 : u ^ 1000 ≤ 1 / 100 := by
    have := hupImpl 1 1000 (by norm_num); rw [pow_one] at this; linarith
  have hUnfoldIdentity_6 : rangeInProof_2 P n N' ≤ u ^ 1000 := by
    unfold rangeInProof_2
    rw [div_le_iff₀ inlInr]
    have e2 := mul_le_mul hPowEqBy_107 hSumMemRange (by positivity) (by positivity)
    have e3Impl := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) hYLePow
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have hRangeEqUnfold : 0 ≤ rangeInProof_2 P n N' := by unfold rangeInProof_2; positivity
  have hE2Impl : 4 * (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ 4 * u ^ 1000 := by
    rw [div_le_iff₀ hq0Impl]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      exact mul_le_mul hSumMemRange (by linarith) (by positivity) (by positivity)
    have e4 := mul_le_mul_of_nonneg_left hYLePow inlInr.le
    linarith
  have hMap_3 : 16 * (rangeBound Y S : ℝ) / Y ≤ 16 * u ^ 200 := by
    rw [div_le_iff₀ hY0Impl]; linarith
  have hPrimesENNRealEqBy_2 : primesENNReal S P n Y N' ≤ 24 * u ^ 200 := by
    unfold primesENNReal
    have := hupImpl 200 1000 (by norm_num)
    linarith
  have hPrimesENNRealEqUnfold_2 : 0 ≤ primesENNReal S P n Y N' := by unfold primesENNReal rangeInProof_2; positivity
  have hPrimesENNRealEqBy : primesENNReal S P n Y N' ≤ u ^ 196 := by
    have e : u ^ 200 ≤ u ^ 196 * (1 / 100) ^ 4 := hsmImpl 196 4
    have := pow_pos hu0 196
    linarith
  have hx0 : 0 ≤ 4 * rangeInProof_2 P n N' := by linarith
  have hx1 : 4 * rangeInProof_2 P n N' ≤ 4 * u ^ 1000 := by linarith
  have hsx : Real.sqrt (4 * rangeInProof_2 P n N') ≤ 2 * u ^ 500 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (2 * u ^ 500) ^ 2 = 4 * u ^ 1000 := by ring
    rw [e]; exact hx1
  have hNormLeX := binEntropyLeSqrt_3 hx0 (by linarith)
  have hinner : Real.binEntropy (4 * rangeInProof_2 P n N') + 4 * rangeInProof_2 P n N' * (n * Real.log P) ≤
      16 * u ^ 498 := by
    have e1 := mul_le_mul_of_nonneg_left (show (n : ℝ) * Real.log P ≤ S by linarith) hx0
    have e2 := mul_le_mul_of_nonneg_right hx1 hS0.le
    have e3Impl : S * u ^ 1000 = u ^ 999 := eSImpl_2 999
    have e4 := hupImpl 498 500 (by norm_num)
    have e5 := hupImpl 498 999 (by norm_num)
    have e6 := hupImpl 498 1000 (by norm_num)
    linarith
  have hEtaNeLeftNeZeroOfMul : injectiveEqCard S P n N' ≤ (u ^ 30) ^ 2 / 4 := by
    unfold injectiveEqCard
    have hs : Real.sqrt (Real.binEntropy (4 * rangeInProof_2 P n N') + 4 * rangeInProof_2 P n N' * (n * Real.log P)) ≤
        4 * u ^ 249 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by have := pow_pos hu0 249; linarith, ?_⟩
      have e : (4 * u ^ 249) ^ 2 = 16 * u ^ 498 := by ring
      rw [e]; exact hinner
    have hA : S + n + 2 ≤ 3 * S := by linarith
    have e := mul_le_mul hA hs (Real.sqrt_nonneg _) (by linarith)
    have e2 : S * u ^ 249 = u ^ 248 := eSImpl_2 248
    have e3Impl := hupImpl 62 248 (by norm_num)
    have e4 : u ^ 62 ≤ u ^ 60 * (1 / 100) ^ 2 := hsmImpl 60 2
    have e5 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have e6 := pow_pos hu0 60
    linarith
  have hrp : primesENNReal S P n Y N' ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
    calc primesENNReal S P n Y N' ^ ((3 : ℝ) / 4) ≤ (u ^ 196) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hPrimesENNRealEqUnfold_2 hPrimesENNRealEqBy (by norm_num)
      _ = u ^ 147 := by
          rw [show u ^ 196 = (u ^ 49) ^ 4 by ring, ← Real.rpow_natCast (u ^ 49) 4,
            ← Real.rpow_mul (by positivity)]
          norm_num
          ring
  have hPowEqBy_343 : sqrtPrimesENNReal S P n Y N' ≤ 4 * u ^ 73 := by
    unfold sqrtPrimesENNReal
    have hs : Real.sqrt (3 * primesENNReal S P n Y N' ^ ((3 : ℝ) / 4) +
        primesENNReal S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2)) ≤ 2 * u ^ 73 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by have := pow_pos hu0 73; linarith, ?_⟩
      have e1 : primesENNReal S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2) ≤ u ^ 196 * (S + 2) :=
        calc _ ≤ primesENNReal S P n Y N' * (S + 2) :=
              mul_le_mul_of_nonneg_left (by linarith) hPrimesENNRealEqUnfold_2
          _ ≤ u ^ 196 * (S + 2) := mul_le_mul_of_nonneg_right hPrimesENNRealEqBy (by linarith)
      have e2 : S * u ^ 196 = u ^ 195 := eSImpl_2 195
      have e3Impl := hupImpl 148 195 (by norm_num)
      have e4 := hupImpl 148 196 (by norm_num)
      have e5 : u ^ 148 ≤ u ^ 147 * (1 / 100) ^ 1 := hsmImpl 147 1
      have e6 := hupImpl 146 147 (by norm_num)
      have e7Impl : (2 * u ^ 73) ^ 2 = 4 * u ^ 146 := by ring
      rw [e7Impl]
      linarith
    linarith
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) hk
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) ht
  have hWittVectorIdentity_2 : sqrtLeOne S k ≤ 20 * u ^ 298 := by
    unfold sqrtLeOne
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have hk3 : (k : ℝ) ^ 3 / rangeBound Y S ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have e3Impl : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1Impl (by norm_num)
    linarith
  have hFinrankEqSubmodule : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + u ^ 30 + (k : ℝ)⁻¹ + t⁻¹ +
      (k : ℝ) ^ 3 / rangeBound Y S)) ≤ u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + u ^ 30 + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / rangeBound Y S ≤ 3 * u ^ 30 := by
      have e1 := hupImpl 31 300 (by norm_num)
      have e2 := hupImpl 31 800 (by norm_num)
      have e3Impl : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := hsmImpl 30 1
      have e4 := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have e3Impl : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := hsmImpl 16 10
    have e4 := pow_pos hu0 16
    have e5 : (u ^ 8 / 2) ^ 2 = u ^ 16 / 4 := by ring
    rw [e5]
    linarith
  have hfin2 : (k : ℝ) * (k + 1) / rangeBound Y S * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have hkkImpl : (k : ℝ) * (k + 1) / rangeBound Y S ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have e3Impl : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1Impl (by norm_num)
      have e4 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ hk1Impl (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right hkkImpl (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := hupImpl 10 798 (by norm_num)
    have e3Impl : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := hsmImpl 8 2
    have e4 := pow_pos hu0 8
    linarith
  refine ⟨⟨by linarith, by linarith, ht1Impl, ?_, ?_, hPY.le, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, hRangeEqUnfold, by linarith, ?_, hPrimesENNRealEqUnfold_2, ?_⟩,
    ⟨hEtaNeLeftNeZeroOfMul, ?_, pow_le_one₀ (by positivity) (hPlaceIdentity_3 30), hPlaceIdentity_3 30⟩, hFinrankEqSubmodule, hfin2⟩
  · exact_mod_cast (show (3 : ℝ) ≤ k by linarith)
  · have e1 : (1 : ℝ) ≤ (k : ℝ) * t := one_le_mul_of_one_le_of_one_le hk1Impl ht1Impl
    have e2 : (k : ℝ) * t ≤ ((k : ℝ) * t) ^ 300 := le_self_pow₀ e1 (by norm_num)
    linarith
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · exact_mod_cast expInProof_149
  · exact_mod_cast (show (rangeBound Y S : ℝ) ≤ P by linarith)
  · exact_mod_cast hAevalEqZero_4
  · have e1 := hupImpl 201 300 (by norm_num)
    have e3Impl : u ^ 201 ≤ u ^ 200 * (1 / 100) ^ 1 := hsmImpl 200 1
    have e2 := mul_le_mul_of_nonneg_left (e1.trans e3Impl) hY0Impl.le
    exact_mod_cast (show (P : ℝ) ≤ Y + rangeBound Y S by linarith)
  · have e0 : u ^ 200 ≤ 1 / 100 := by
      have := hupImpl 1 200 (by norm_num); rw [pow_one] at this; linarith
    have e1 := mul_le_mul_of_nonneg_left e0 hY0Impl.le
    exact_mod_cast (show 4 * (rangeBound Y S : ℝ) + k ≤ P by linarith)
  · have e1 := hupImpl 231 300 (by norm_num)
    have e3Impl : u ^ 231 ≤ u ^ 230 * (1 / 100) ^ 1 := hsmImpl 230 1
    have e4 := mul_le_mul_of_nonneg_left (e1.trans e3Impl) hY0Impl.le
    have e5 := mul_le_mul_of_nonneg_left hHImpl.le (pow_nonneg hu0.le 30)
    have e7Impl := hPlaceIdentity_3 30
    linarith
  · exact_mod_cast (show (2 : ℝ) ≤ Y by linarith)
  · exact_mod_cast (show (2 : ℝ) ≤ N' by linarith)
  · unfold rangeBound
    apply Nat.le_floor
    rw [hu]
    linarith
  · have := pow_le_pow_right₀ hS1 (show 5 ≤ 1000 by norm_num); linarith
  · exact_mod_cast hSumMemRange.trans hN'
  · exact_mod_cast (pow_le_pow_left₀ hP0.le hP2 (n + 1)).trans
      ((pow_le_pow_right₀ hExpEqLogLeIffLeExp (by omega)).trans hq)
  · exact hUnfoldIdentity_6.trans (hupImpl 20 1000 (by norm_num))
  · have := hPlaceIdentity_3 196; linarith
  · have e1 := hupImpl 61 73 (by norm_num)
    have e2 := hupImpl 61 298 (by norm_num)
    have e3Impl : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := hsmImpl 60 1
    have e5 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have e6 := pow_pos hu0 60
    rw [e5]
    linarith

end PowLeNamesEtaSideData
end ZeroFreeHalfPlane
