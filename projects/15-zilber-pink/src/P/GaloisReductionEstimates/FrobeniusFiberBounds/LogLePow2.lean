module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ZpowNonnegZpowLeOneOfNonposTheory

theorem tEqLeSelfPowLe {realInProof : ℝ} (hT : 100 ≤ realInProof) : 100 ≤ realInProof ^ 30 :=
  hT.trans (le_self_pow₀ (by linarith) (by norm_num))

theorem powBoundInProof_1314 {realInProof : ℝ} (hT : 100 ≤ realInProof) {a b : ℤ} (hab : a + 1 ≤ b) : realInProof ^ a ≤ realInProof ^ b / 100 := by
  have h0 : 0 < realInProof := by linarith
  have h1 : realInProof ^ a = realInProof ^ b * realInProof ^ (a - b) := by rw [← zpow_add₀ h0.ne']; ring_nf
  have h2 : realInProof ^ (a - b) ≤ realInProof ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith) (by omega)
  have h3 : realInProof ^ (-1 : ℤ) ≤ 1 / 100 := by
    rw [zpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hT
  have h4 : 0 ≤ realInProof ^ b := zpow_nonneg h0.le _
  rw [h1]; nlinarith

theorem powIdentity_477 (realInProof : ℝ) (n : ℤ) : (realInProof ^ 30) ^ n = realInProof ^ (30 * n) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

theorem powBoundInProof_508 {realInProof x : ℝ} (hT : 100 ≤ realInProof) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ realInProof ^ 6) :
    (x + 1) * (realInProof ^ 30) ^ (-8 : ℤ) ≤ realInProof ^ (-200 : ℤ) := by
  have h0 : 0 < realInProof := by linarith
  have hx3 : x ≤ realInProof ^ 3 := by
    by_contra h
    push_neg at h
    have : (realInProof ^ 3) ^ 2 < x ^ 2 := by
      exact pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith
  have h4 : x + 1 ≤ realInProof ^ (4 : ℤ) := by
    have e : realInProof ^ 4 = realInProof ^ 3 * realInProof := pow_succ realInProof 3
    have p3Impl : 1 ≤ realInProof ^ 3 := one_le_pow₀ (by linarith)
    have : realInProof ^ 3 + 1 ≤ realInProof ^ 4 := by rw [e]; nlinarith
    exact_mod_cast (show x + 1 ≤ realInProof ^ (4 : ℕ) by linarith)
  rw [powIdentity_477]
  have h5 : realInProof ^ (4 : ℤ) * realInProof ^ (30 * -8 : ℤ) = realInProof ^ (-236 : ℤ) := by
    rw [← zpow_add₀ h0.ne']; norm_num
  have h6Impl := powBoundInProof_1314 hT (a := -236) (b := -200) (by norm_num)
  have h7 : 0 ≤ realInProof ^ (30 * -8 : ℤ) := zpow_nonneg h0.le _
  have h8Impl : 0 ≤ realInProof ^ (-200 : ℤ) := zpow_nonneg h0.le _
  nlinarith

theorem powBoundInProof_47 {realInProof β : ℝ} (hT : 100 ≤ realInProof) (hβ : 0 ≤ β) :
    20 * β * (realInProof ^ 30) ^ (-20 : ℤ) ≤ β * realInProof ^ (-140 : ℤ) := by
  have h0 : 0 < realInProof := by linarith
  rw [powIdentity_477, show (30 : ℤ) * -20 = -600 by norm_num]
  have h1 := powBoundInProof_1314 hT (a := -600) (b := -140) (by norm_num)
  have h2 : 0 ≤ realInProof ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h3 := mul_le_mul_of_nonneg_left h1 hβ
  have h4 := mul_nonneg hβ h2
  nlinarith

theorem sqrtBound_13 {realInProof β t x : ℝ} (hT : 100 ≤ realInProof) (ht0Impl : 0 ≤ t) (ht : t ≤ β) (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ realInProof ^ 6) : t * (x + 1) * (realInProof ^ 30) ^ (-8 : ℤ) ≤ β * realInProof ^ (-140 : ℤ) := by
  have h0 : 0 < realInProof := by linarith
  have h1 := powBoundInProof_508 hT hx0 hx
  have h2 := powBoundInProof_1314 hT (a := -200) (b := -140) (by norm_num)
  have h3 : 0 ≤ realInProof ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h4 : 0 ≤ (x + 1) * (realInProof ^ 30) ^ (-8 : ℤ) := by positivity
  calc t * (x + 1) * (realInProof ^ 30) ^ (-8 : ℤ) = t * ((x + 1) * (realInProof ^ 30) ^ (-8 : ℤ)) := by ring
    _ ≤ β * realInProof ^ (-140 : ℤ) := by nlinarith

theorem powBoundInProof_465 {realInProof β IntermediateFieldFiniteDimensional_2 : ℝ} (hT : 100 ≤ realInProof) (hβ : 0 ≤ β) (hValueNonneg_90 : 0 ≤ IntermediateFieldFiniteDimensional_2)
    (coeEvalRingHom : IntermediateFieldFiniteDimensional_2 ≤ β * realInProof ^ 2) : realInProof ^ (-40 : ℤ) * IntermediateFieldFiniteDimensional_2 ≤ β := by
  have h0 : 0 < realInProof := by linarith
  have h1 : realInProof ^ (-40 : ℤ) * realInProof ^ (2 : ℤ) = realInProof ^ (-38 : ℤ) := by rw [← zpow_add₀ h0.ne']; norm_num
  have h2 : realInProof ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have h3 : 0 ≤ realInProof ^ (-40 : ℤ) := zpow_nonneg h0.le _
  have h4 : (realInProof ^ (2 : ℤ)) = realInProof ^ 2 := by norm_cast
  calc realInProof ^ (-40 : ℤ) * IntermediateFieldFiniteDimensional_2 ≤ realInProof ^ (-40 : ℤ) * (β * realInProof ^ 2) := mul_le_mul_of_nonneg_left coeEvalRingHom h3
    _ = β * (realInProof ^ (-40 : ℤ) * realInProof ^ (2 : ℤ)) := by rw [h4]; ring
    _ ≤ β := by rw [h1]; nlinarith

theorem logLePow_24 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have hT0Impl : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hT0Impl
  push_cast at h2
  nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ZpowNonnegZpowLeOneOfNonposTheory
