module

public import Mathlib

@[expose] public section

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.RpowNonnegRpowMulTheory

theorem logBound_362 {T h Θ N z D ε S C : ℝ} {n M c c₀ : ℕ} (hc : 20000 ≤ c) (hc₀ : 2 * c₀ + 1 ≤ c)
    (hT : (100 : ℝ) ^ c ≤ T) (hΘ : 100 ≤ Θ) (hPowBound_3 : Θ ^ c ≤ T) (hh : T ^ c ≤ h)
    (hN1 : 1 ≤ N) (cardInProof_125 : N ≤ T ^ (1 / 2000 : ℝ)) (hM1 : 1 ≤ (M : ℝ)) (hM : (M : ℝ) ≤ Θ)
    (hz1Impl : Real.log 2 ≤ z) (hz : z ≤ Θ) (hn : (n : ℝ) ≤ 2 * T ^ (1 / (c : ℝ)))
    (hAlgebraMapLeT : c * Real.log (h * T) ≤ n) (hD : 0 ≤ D) (transcendentalZMod : N * D ≤ h * T / 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (hS : 0 ≤ S) (hSM : S ≤ M * n) (hC : 70 ≤ C) :
    (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
        (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z)
        ≤ (h * T) ^ 2 / 10 ^ 9 ∧
      (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
        (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z) +
        T ^ 6 * Real.log ((h * T) ^ 2) ≤ N * D - N * h * S * z + C * h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1) := by
  have hc0 : (20000 : ℝ) ≤ c := by exact_mod_cast hc
  have hmarkedImpl : (100 : ℝ) ^ (20000 : ℕ) ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) hc) hT
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hmarkedImpl
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one coefficientNormInProof
  set s : ℝ := T ^ ((20000 : ℝ)⁻¹) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hT0Impl.le _
  have hsTImpl : s ^ (20000 : ℕ) = T := by
    simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hT0Impl.le (n := 20000) (by norm_num)
  have hTransLeIdentity_2 : 100 ≤ s := by
    have e : ((100 : ℝ) ^ (20000 : ℕ)) ^ ((20000 : ℝ)⁻¹) = 100 := by
      simpa only [Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 100) (n := 20000) (by norm_num)
    have := Real.rpow_le_rpow (by positivity) hmarkedImpl (by norm_num : (0 : ℝ) ≤ (20000 : ℝ)⁻¹)
    rwa [e] at this
  clear hmarkedImpl
  have hs1 : 1 ≤ s := by linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have hu : T ^ (1 / (c : ℝ)) ≤ s :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by rw [one_div]; exact inv_anti₀ (by norm_num) hc0)
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hcneImpl : c ≠ 0 := by omega
  have hSBound_11 : Θ ≤ s := by
    have e := Real.pow_rpow_inv_natCast hFrameIdentity_4 hcneImpl
    have h' := Real.rpow_le_rpow (pow_nonneg hFrameIdentity_4 c) hPowBound_3 (inv_nonneg.2 hcpos.le)
    rw [e] at h'
    exact h'.trans (by rw [← one_div]; exact hu)
  have hn2 : (n : ℝ) ≤ 2 * s := hn.trans (by linarith)
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hMs : (M : ℝ) ≤ s := hM.trans hSBound_11
  have hz0Impl : 0 < z := lt_of_lt_of_le (Real.log_pos (by norm_num)) hz1Impl
  have hzs : z ≤ s := hz.trans hSBound_11
  have hNsImpl : N ≤ s ^ 10 := by
    have e : T ^ (1 / 2000 : ℝ) = s ^ (10 : ℕ) := by
      rw [hs, ← Real.rpow_mul_natCast hT0Impl.le]; norm_num
    rw [e] at cardInProof_125; exact cardInProof_125
  have hPowEqPowLePowRight_59 : s ^ 15 ≤ T := by rw [← hsTImpl]; exact pow_le_pow_right₀ hs1 (by norm_num)
  have hPowEqBy_720 : 114 * s ^ 14 ≤ T := by
    have hPowEqPowBound_15 : s ^ 16 ≤ T := by rw [← hsTImpl]; exact pow_le_pow_right₀ hs1 (by norm_num)
    have e : s ^ 16 = s ^ 2 * s ^ 14 := by ring
    have e2 : s ^ 2 = s * s := by ring
    have h2 : (100 : ℝ) * 100 ≤ s * s := mul_le_mul hTransLeIdentity_2 hTransLeIdentity_2 (by norm_num) hs0
    have := mul_le_mul_of_nonneg_right (show (10000 : ℝ) ≤ s ^ 2 by linarith) (pow_nonneg hs0 14)
    linarith [pow_nonneg hs0 14]
  have hPowLeT_3 : (10 : ℝ) ^ 9 ≤ T := by
    have h5 : (100 : ℝ) ^ 5 ≤ s ^ 5 := pow_le_pow_left₀ (by norm_num) hTransLeIdentity_2 5
    have h5' : s ^ 5 ≤ T := by rw [← hsTImpl]; exact pow_le_pow_right₀ hs1 (by norm_num)
    norm_num at h5; linarith
  have hMulEqBy_203 : 4 * s ≤ T := by
    have : s ^ 2 ≤ T := by rw [← hsTImpl]; exact pow_le_pow_right₀ hs1 (by norm_num)
    have e : s * s = s ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right hTransLeIdentity_2 hs0
    linarith
  have isPreconnectedInProof_12 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ coefficientNormInProof
  have hh1Impl : 1 ≤ h := isPreconnectedInProof_12.trans hh
  have listHeightLog : 0 < h := by linarith
  have hLe_56 : T ^ 7 ≤ h := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans hh
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hL0Impl : 0 ≤ Real.log (h * T) := Real.log_nonneg hMulEqOneLeMulOfOneLeOfOneLe
  have hc1 : (1 : ℝ) ≤ c := by linarith
  have hOneLeLog_2 : Real.log (h * T) ≤ n := le_trans (le_mul_of_one_le_left hL0Impl hc1) hAlgebraMapLeT
  have hMulNeZeroDistinct_2 : ((2 * c₀ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc₀
  push_cast at hMulNeZeroDistinct_2
  have hToPairIdentity_2 : (2 * c₀ + 1 : ℝ) * Real.log (h * T) ≤ n :=
    le_trans (mul_le_mul_of_nonneg_right hMulNeZeroDistinct_2 hL0Impl) hAlgebraMapLeT
  have hLogIdentity_3 : Real.log ((h * T) ^ 2) = 2 * Real.log (h * T) := by rw [Real.log_pow]; push_cast; ring
  have hLogBound_63 : T ^ 6 * Real.log ((h * T) ^ 2) ≤ h := by
    rw [hLogIdentity_3]
    have h1 : T ^ 6 * (2 * Real.log (h * T)) ≤ T ^ 6 * T := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h2 : T ^ 6 * T = T ^ 7 := by ring
    linarith
  have l2Impl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hOutIdentity : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 5 * n * Real.log 2 + (2 * c₀ + 1) * Real.log (h * T) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    have : (0 : ℝ) ≤ 2 * c₀ + 1 := by positivity
    have := mul_nonneg this hL0Impl
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hn0Impl) (by linarith : (0 : ℝ) ≤ Real.log 2)
    rw [hP]; linarith
  have ncardInProof_6 : P ≤ 5 * n := by
    have e : 5 * (n : ℝ) * Real.log 2 = (n : ℝ) * (5 * Real.log 2) := by ring
    have := mul_le_mul_of_nonneg_left (show 5 * Real.log 2 ≤ 4 by linarith) hn0Impl
    rw [hP]; linarith
  have hPowNePowNeZero_8 : 0 ≤ (M : ℝ) * N := by positivity
  have hB : N * h * S * P ≤ 5 * (M * N * h * n ^ 2) := by
    have e1 : S * P ≤ (M * n) * (5 * n) := mul_le_mul hSM ncardInProof_6 hP0 (by positivity)
    have e2 : N * h * (S * P) ≤ N * h * ((M * n) * (5 * n)) := mul_le_mul_of_nonneg_left e1 (by positivity)
    ring_nf at e2 ⊢; linarith
  have hExpIdentity_6 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hValueNonneg_40 : T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (s ^ 27)⁻¹ := by
    calc T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ T ^ ((20000 : ℝ)⁻¹ * (-27)) :=
          Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = (s ^ 27)⁻¹ := by rw [Real.rpow_mul hT0Impl.le, ← hs, Real.rpow_neg hs0]; simp
  have hExpPosIdentity_2 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_nonneg hT0Impl.le _
  have hLeRflIdentity_3 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg hT0Impl.le _
  have hnz : (n : ℝ) * z ^ 2 ≤ 2 * s ^ 3 := by
    have : z ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hz0Impl.le hzs 2
    have := mul_le_mul hn2 this (by positivity) (by positivity)
    have e : 2 * s * s ^ 2 = 2 * s ^ 3 := by ring
    linarith
  have hnz0 : 0 ≤ (n : ℝ) * z ^ 2 := by positivity
  have h80 : 80 * s ^ 3 ≤ s ^ 27 := by
    have zModCastHom_3 : 100 ≤ s ^ 24 := le_trans hTransLeIdentity_2 (le_self_pow₀ hs1 (by norm_num))
    have e : s ^ 27 = s ^ 3 * s ^ 24 := by ring
    have := mul_le_mul_of_nonneg_left zModCastHom_3 (pow_nonneg hs0 3)
    linarith [pow_nonneg hs0 3]
  have finsuppSingle_53 : 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * (n * z ^ 2) ≤ 1 := by
    have hPowEqBy_280 : 0 < s ^ 27 := by positivity
    have a1 : 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) ≤ 40 * (s ^ 27)⁻¹ := by linarith
    have a2 := mul_le_mul a1 hnz hnz0 (by positivity)
    have a3 : 40 * (s ^ 27)⁻¹ * (2 * s ^ 3) = 80 * s ^ 3 / s ^ 27 := by field_simp; ring
    have a4Impl : 80 * s ^ 3 / s ^ 27 ≤ 1 := (div_le_one hPowEqBy_280).2 h80
    linarith
  have hAlgebraMapEqBy_19 : 10 / z ≤ 15 := by rw [div_le_iff₀ hz0Impl]; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z :=
    ⟨_, rfl⟩
  have hA' : A ≤ 40 * ε * (n * z ^ 2) + 16 := by
    have : A = 40 * ε * (n * z ^ 2) + 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * (n * z ^ 2) + 10 / z := by
      rw [hA]; ring
    linarith
  have hK0 : 0 ≤ (M : ℝ) * N * h := by positivity
  have hKA : (M : ℝ) * N * h * A ≤ (M : ℝ) * N * h * (40 * ε * (n * z ^ 2) + 16) := mul_le_mul_of_nonneg_left hA' hK0
  have hLogHeightEqFinrank : h ≤ (M : ℝ) * N * h := by
    have := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hM1 hN1) listHeightLog.le
    linarith
  have hexpImpl : (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
      (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z) =
        N * D - N * h * S * z + h + N * h * S * P + (M : ℝ) * N * h * A := by
    rw [hP, hA]; ring
  constructor
  · rw [hexpImpl]
    have hinImpl : 5 * (n : ℝ) ^ 2 + 10 * (n * z ^ 2) + 17 ≤ 57 * s ^ 3 := by
      have : (n : ℝ) ^ 2 ≤ 4 * s ^ 2 := by
        have := pow_le_pow_left₀ hn0Impl hn2 2
        have e : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
        linarith
      have : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
      have : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ hs1
      linarith
    have hMN : (M : ℝ) * N ≤ s * s ^ 10 := mul_le_mul hMs hNsImpl (by linarith) hs0
    have hLogEqAddNonneg : 0 ≤ 5 * (n : ℝ) ^ 2 + 10 * (n * z ^ 2) + 17 := by positivity
    have hprodImpl : (M : ℝ) * N * (5 * n ^ 2 + 10 * (n * z ^ 2) + 17) ≤ (s * s ^ 10) * (57 * s ^ 3) :=
      mul_le_mul hMN hinImpl hLogEqAddNonneg (by positivity)
    have hEquivIdentity_3 : (M : ℝ) * N * (5 * n ^ 2 + 10 * (n * z ^ 2) + 17) ≤ T / 2 := by
      have : (s * s ^ 10) * (57 * s ^ 3) = 57 * s ^ 14 := by ring
      linarith
    have hLe_64 := mul_le_mul_of_nonneg_left hEquivIdentity_3 listHeightLog.le
    have hPowEqMulLeMulOfNonnegRight_19 : ε * (n * z ^ 2) ≤ 1 / 4 * (n * z ^ 2) := mul_le_mul_of_nonneg_right hε' hnz0
    have hLogLeZ : 0 ≤ N * h * S * z := by positivity
    have hhT : h * T ≤ (h * T) ^ 2 / 10 ^ 9 := by
      rw [le_div_iff₀ (by norm_num), sq]
      exact mul_le_mul_of_nonneg_left (le_trans hPowLeT_3 (le_mul_of_one_le_left hT0Impl.le hh1Impl)) (by positivity)
    have hValueNonneg_77 : (M : ℝ) * N * h * (ε * (n * z ^ 2)) ≤ (M : ℝ) * N * h * (1 / 4 * (n * z ^ 2)) :=
      mul_le_mul_of_nonneg_left hPowEqMulLeMulOfNonnegRight_19 hK0
    ring_nf at transcendentalZMod hLogLeZ hB hKA hValueNonneg_77 hLogHeightEqFinrank hLe_64 hhT ⊢
    linarith
  · rw [hexpImpl]
    have hClosedBallMembership : 0 ≤ (n : ℝ) ^ 2 + ε * n * z ^ 2 + 1 := by positivity
    have hCK : 70 * (h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1)) ≤ C * (h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    have hK1 : (M : ℝ) * N * h * (n ^ 2) ≥ 0 := by positivity
    have hK2 : (M : ℝ) * N * h * (ε * (n * z ^ 2)) ≥ 0 := by positivity
    ring_nf at hLogBound_63 hB hKA hLogHeightEqFinrank hCK hK1 hK2 hK0 ⊢
    linarith

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.RpowNonnegRpowMulTheory
