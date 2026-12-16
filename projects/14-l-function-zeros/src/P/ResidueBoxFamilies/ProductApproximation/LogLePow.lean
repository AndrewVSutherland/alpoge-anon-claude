module

public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition.RpowNonnegRpowAddTheory

theorem logBound_250 {n cS cg : ℕ} {h T : ℝ} (hT : 1 ≤ T) (hh : 1 ≤ h) (hc : cg + 1 ≤ cS)
    (hcnImpl : (cS : ℝ) * Real.log (h * T) ≤ n) (hn : 2 ≤ n) :
    ((n : ℝ) + 1) * Real.log 5 + (cg : ℝ) * Real.log T ≤ (((6 * n : ℕ) : ℝ) - 1) * Real.log 2 := by
  have hl2Impl := Real.log_two_gt_d9
  have hLogEqLogLeSubOneOfPos : Real.log (5 / 4 : ℝ) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : Real.log ((2 : ℝ) ^ 2) = ((2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
    norm_num at this
    linarith
  have h5 : Real.log 5 = Real.log (5 / 4) + 2 * Real.log 2 := by
    rw [← h4, ← Real.log_mul (by norm_num : (5 / 4 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]
    norm_num
  have hValueNonneg_49 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hLogBound_42 : Real.log T ≤ Real.log (h * T) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hcg : (cg : ℝ) ≤ cS := by exact_mod_cast (Nat.le_succ cg).trans hc
  have hA : (cg : ℝ) * Real.log T ≤ n :=
    (mul_le_mul hcg hLogBound_42 hValueNonneg_49 (Nat.cast_nonneg _)).trans hcnImpl
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have colIdentityMemValuationSubring := mul_le_mul_of_nonneg_left hLogEqLogLeSubOneOfPos (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
  have BinaryPolynomialImpl := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * (n : ℝ) - 3) (by linarith : (0 : ℝ) ≤ Real.log 2 - 0.6931471803)
  push_cast
  rw [h5]
  nlinarith

private theorem powBoundInProof_832 {Θ T : ℝ} {cS : ℕ} (hΘ : 1 ≤ Θ) (hc : 3000000 ≤ cS) (hT : Θ ^ cS ≤ T) {r : ℝ}
    (hr : 0 ≤ r) : Θ ^ ((3000000 : ℝ) * r) ≤ T ^ r := by
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ ((3000000 : ℝ) * r) = (Θ ^ (3000000 : ℝ)) ^ r := Real.rpow_mul hFrameIdentity_4 _ _
    _ = (Θ ^ (3000000 : ℕ)) ^ r := by rw [← Real.rpow_natCast]; norm_num
    _ ≤ (Θ ^ cS) ^ r := Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ hΘ hc) hr
    _ ≤ T ^ r := Real.rpow_le_rpow (by positivity) hT hr

private theorem powBoundInProof_378 {Θ T : ℝ} {cS : ℕ} (hΘ : 1 ≤ Θ) (hc : 3000000 ≤ cS) (hT : Θ ^ cS ≤ T) {r : ℝ}
    (hr : 0 ≤ r) (a : ℕ) (ha : (a : ℝ) = 3000000 * r) : Θ ^ a ≤ T ^ r := by
  have h := powBoundInProof_832 hΘ hc hT hr
  rwa [← ha, Real.rpow_natCast] at h

private theorem powLeF {Θ c : ℝ} (hΘ : 1 ≤ Θ) (hc : c ≤ Θ) {a b : ℕ} (hab : a < b) : c * Θ ^ a ≤ Θ ^ b := by
  have e : Θ ^ b = Θ ^ (b - a) * Θ ^ a := by rw [← pow_add, Nat.sub_add_cancel hab.le]
  rw [e]
  have h1 : Θ ≤ Θ ^ (b - a) := le_self_pow₀ hΘ (by omega)
  exact mul_le_mul_of_nonneg_right (hc.trans h1) (pow_nonneg (by linarith) _)

theorem powLeSqrt_5 {Θ T : ℝ} {cS : ℕ} (hΘ : 100 ≤ Θ) (hc : 3000000 ≤ cS) (hT : Θ ^ cS ≤ T) :
    (⌈Θ ^ 1000⌉₊ : ℝ) ≤ T ^ (1 / 2000 : ℝ) ∧
      Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) * Θ ^ 200 * (T ^ (-(4 / 5 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(3 / 4 : ℝ)) ∧
      T ^ (1 / 1000 : ℝ) / 3 ≤ 2 / 5 * T ^ (1 / 1000 : ℝ) - Θ ^ 500 := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := (one_le_pow₀ hOneStrictBound_2).trans hT
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hP1 : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ hOneStrictBound_2
  have hN : (⌈Θ ^ 1000⌉₊ : ℝ) ≤ 2 * Θ ^ 1000 := by
    have := Nat.ceil_lt_add_one (pow_nonneg hFrameIdentity_4 1000)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Θ ^ 1500 ≤ T ^ (1 / 2000 : ℝ) := powBoundInProof_378 hOneStrictBound_2 hc hT (by norm_num) 1500 (by norm_num)
    have h2 : 2 * Θ ^ 1000 ≤ Θ ^ 1500 := powLeF hOneStrictBound_2 (by linarith) (by norm_num)
    linarith
  · have hs : Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) ≤ 2 * Θ ^ 500 := by
      have e : (2 * Θ ^ 500) ^ 2 = 4 * Θ ^ 1000 := by ring
      calc Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) ≤ Real.sqrt ((2 * Θ ^ 500) ^ 2) :=
            Real.sqrt_le_sqrt (by rw [e]; linarith)
        _ = 2 * Θ ^ 500 := Real.sqrt_sq (mul_nonneg (by norm_num) (pow_nonneg hFrameIdentity_4 _))
    have h9Impl : T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(4 / 5 : ℝ)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hPowEqPowLePowRight_2 : 0 ≤ T ^ (-(4 / 5 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
    have hPowEqRpowNonneg_2 : 0 ≤ T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
    have ltTransPolynomialIdentityLt : T ^ (-(3 / 4 : ℝ)) = T ^ (1 / 20 : ℝ) * T ^ (-(4 / 5 : ℝ)) := by
      rw [← Real.rpow_add hT0Impl]
      norm_num
    have memComplSingletonIff : 4 * Θ ^ 700 ≤ T ^ (1 / 20 : ℝ) :=
      (powLeF hOneStrictBound_2 (by linarith) (by norm_num : 700 < 150000)).trans
        (powBoundInProof_378 hOneStrictBound_2 hc hT (by norm_num) 150000 (by norm_num))
    have hTBound_3 : 0 ≤ Θ ^ 200 := pow_nonneg hFrameIdentity_4 _
    calc Real.sqrt (⌈Θ ^ 1000⌉₊ : ℝ) * Θ ^ 200 * (T ^ (-(4 / 5 : ℝ)) + T ^ (-(9 / 10 : ℝ)))
        ≤ (2 * Θ ^ 500) * Θ ^ 200 * (2 * T ^ (-(4 / 5 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hs hTBound_3) (by linarith) (add_nonneg hPowEqPowLePowRight_2 hPowEqRpowNonneg_2)
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hFrameIdentity_4 _)) hTBound_3)
      _ = (4 * Θ ^ 700) * T ^ (-(4 / 5 : ℝ)) := by ring
      _ ≤ T ^ (1 / 20 : ℝ) * T ^ (-(4 / 5 : ℝ)) := mul_le_mul_of_nonneg_right memComplSingletonIff hPowEqPowLePowRight_2
      _ = T ^ (-(3 / 4 : ℝ)) := ltTransPolynomialIdentityLt.symm
  · have h1 : 15 * Θ ^ 500 ≤ T ^ (1 / 1000 : ℝ) :=
      (powLeF hOneStrictBound_2 (by linarith) (by norm_num : 500 < 3000)).trans
        (powBoundInProof_378 hOneStrictBound_2 hc hT (by norm_num) 3000 (by norm_num))
    linarith

theorem eNNRealLeCons {x subringInProof_43 h T : ℝ} {n P h₀ : ℕ} (hx : 3 ≤ x) (hn : (n : ℝ) ≤ x) (hn1 : 1 ≤ n)
    (h2 : (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P) (hhT : 1 ≤ Real.log (h * T)) (hKs : 1000 * ((P : ℝ) + 2) ≤ subringInProof_43)
    (hS : subringInProof_43 * Real.log x ^ 2 * Real.log (h * T) ^ 2 ≤ n) :
    100 * ((h₀ : ℝ) + 1) * Real.log (h * T) ≤ n := by
  have hl2Impl := Real.log_two_gt_d9
  have hn0Impl : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hLogLeLx : 1 ≤ Real.log x := by
    have he := Real.exp_one_lt_d9
    have : Real.log (Real.exp 1) ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith)
    rwa [Real.log_exp] at this
  have hln : Real.log n ≤ Real.log x := Real.log_le_log hn0Impl hn
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have differentiableOnEqExp : (h₀ : ℝ) * Real.log 2 ≤ Real.log 2 + P * Real.log n := by
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Real.log_mul (by norm_num) (pow_pos hn0Impl P).ne', Real.log_pow] at this
  have hA : (h₀ : ℝ) ≤ 1 + 2 * P * Real.log x := by
    by_contra hc
    push_neg at hc
    have m1 := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < Real.log 2)
    have prodEqMul := mul_le_mul_of_nonneg_left hln hP0
    have maxLeMaxRightMap := mul_nonneg (mul_nonneg hP0 (by linarith : (0 : ℝ) ≤ Real.log x))
      (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)
    nlinarith
  have hL0Impl : (0 : ℝ) ≤ Real.log (h * T) := by linarith
  have hB : (h₀ : ℝ) + 1 ≤ 2 * ((P : ℝ) + 2) * Real.log x := by nlinarith
  have hu : 1 ≤ Real.log x * Real.log (h * T) := one_le_mul_of_one_le_of_one_le hLogLeLx hhT
  have hSubringIdentity_32 : 200 * ((P : ℝ) + 2) ≤ subringInProof_43 := by linarith
  calc 100 * ((h₀ : ℝ) + 1) * Real.log (h * T)
      ≤ 100 * (2 * ((P : ℝ) + 2) * Real.log x) * Real.log (h * T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) hL0Impl
    _ = (200 * ((P : ℝ) + 2)) * (Real.log x * Real.log (h * T)) := by ring
    _ ≤ subringInProof_43 * (Real.log x * Real.log (h * T)) ^ 2 :=
        mul_le_mul hSubringIdentity_32 (by nlinarith) (by linarith) (by linarith)
    _ = subringInProof_43 * Real.log x ^ 2 * Real.log (h * T) ^ 2 := by ring
    _ ≤ n := hS

theorem logLePow_11 {x C subringInProof_43 h T : ℝ} {n eq : ℕ} (hx : 3 ≤ x) (hn : (n : ℝ) ≤ x) (hn1 : 1 ≤ n) (hC : 0 ≤ C)
    (heq : (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n) (hh : 1 ≤ h) (hT : 1 ≤ T) (hKs : 10 ^ 6 * C ≤ subringInProof_43)
    (hS : subringInProof_43 * Real.log x ^ 2 * Real.log (h * T) ^ 2 ≤ n) :
    10 ^ 5 * (eq : ℝ) * Real.log T ^ 2 ≤ (n : ℝ) ^ 2 := by
  have hl2Impl := Real.log_two_gt_d9
  have hn0Impl : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hLogLeLx : 1 ≤ Real.log x := by
    have he := Real.exp_one_lt_d9
    have : Real.log (Real.exp 1) ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith)
    rwa [Real.log_exp] at this
  have hln : Real.log n ≤ Real.log x := Real.log_le_log hn0Impl hn
  have hCastNonnegIdentity_4 : (0 : ℝ) ≤ eq := Nat.cast_nonneg _
  have hE : (eq : ℝ) ≤ 2 * C * n * Real.log x := by
    have m1 := mul_le_mul_of_nonneg_left hln (mul_nonneg hC hn0Impl.le)
    have prodEqMul := mul_nonneg hCastNonnegIdentity_4 (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)
    nlinarith
  have hT0Impl : 0 ≤ Real.log T := Real.log_nonneg hT
  have hAddOrderOfEqN : Real.log T ≤ Real.log (h * T) := Real.log_le_log (by linarith) (by nlinarith)
  have hT2Impl : Real.log T ^ 2 ≤ Real.log (h * T) ^ 2 := pow_le_pow_left₀ hT0Impl hAddOrderOfEqN 2
  have hk1Impl : Real.log x ≤ Real.log x ^ 2 := by nlinarith
  have extInProof_5 : 0 ≤ 2 * 10 ^ 5 * C * Real.log (h * T) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _)
  have hK : 2 * 10 ^ 5 * C * Real.log x * Real.log (h * T) ^ 2 ≤ n := by
    calc 2 * 10 ^ 5 * C * Real.log x * Real.log (h * T) ^ 2
        = (2 * 10 ^ 5 * C * Real.log (h * T) ^ 2) * Real.log x := by ring
      _ ≤ (2 * 10 ^ 5 * C * Real.log (h * T) ^ 2) * Real.log x ^ 2 := mul_le_mul_of_nonneg_left hk1Impl extInProof_5
      _ = (2 * 10 ^ 5 * C) * (Real.log x ^ 2 * Real.log (h * T) ^ 2) := by ring
      _ ≤ subringInProof_43 * (Real.log x ^ 2 * Real.log (h * T) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = subringInProof_43 * Real.log x ^ 2 * Real.log (h * T) ^ 2 := by ring
      _ ≤ n := hS
  calc 10 ^ 5 * (eq : ℝ) * Real.log T ^ 2
      ≤ 10 ^ 5 * (2 * C * n * Real.log x) * Real.log (h * T) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num)) hT2Impl (sq_nonneg _)
          (mul_nonneg (by norm_num) (by linarith))
    _ = (n : ℝ) * (2 * 10 ^ 5 * C * Real.log x * Real.log (h * T) ^ 2) := by ring
    _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hK hn0Impl.le
    _ = (n : ℝ) ^ 2 := by ring

end ArtinLSeries.CutOutInWeightImpl.PermCondition.RpowNonnegRpowAddTheory
