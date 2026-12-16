module
public import P.ResidueBoxFamilies.OrderReduction.LogLeH

@[expose] public section

noncomputable section

namespace ArtinLSeries.Base.BaseRpowLeRpowTheory.LamLowDepData

open ZeroFreeHalfPlane ArtinLSeries

variable {C₀ C addSubgroupLam ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h ε Θ : ℝ} {n κ subringInProof_13 N : ℕ}
  (H : LamLowDepData C₀ C addSubgroupLam ϑ B K ce x sc h ε Θ n κ subringInProof_13 N)
include H

theorem sqrtBound_5 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9)) ≤
    sqrtInProof_16 C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
  have hk := H.oneBound_55
  have hn := H.nBound
  have hl := H.oneLeLog_28
  have hε0 := H.valuePos_101
  have hC := H.hC
  have hq : 1 ≤ ((n : ℝ) + 1) * n * Real.log n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hn) hl
  have hL : Real.log ε⁻¹ + 2 ≤ (2 * C₀ + 10) * Real.log n := by rw [H.logIdentity_117]; nlinarith
  have hA : Real.sqrt N * Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) ≤
      Real.sqrt (2 * C₀ + 10) * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N),
      ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 * C₀ + 10 by linarith [H.hC₀])]
    apply Real.sqrt_le_sqrt
    have hp : 0 ≤ (κ : ℝ) * N * (n + 1) * n := by positivity
    calc (N : ℝ) * ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2))
        = ((κ : ℝ) * N * (n + 1) * n) * (Real.log ε⁻¹ + 2) := by ring
      _ ≤ ((κ : ℝ) * N * (n + 1) * n) * ((2 * C₀ + 10) * Real.log n) := mul_le_mul_of_nonneg_left hL hp
      _ = (2 * C₀ + 10) * ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by ring
  have h6Impl : (n : ℝ) ^ 6 * ε ≤ 1 := by
    have hr := H.powPos_10
    have hr1 := H.matrixZModLeOne
    rw [H.infinitePlaceUnits, div_pow, ← mul_div_assoc, div_le_one (pow_pos (pow_pos H.nStrictBound 4) 2)]
    calc (n : ℝ) ^ 6 * ((n : ℝ) ^ (-C₀)) ^ 2 ≤ (n : ℝ) ^ 6 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr1) (by positivity)
      _ = (n : ℝ) ^ 6 := by ring
      _ ≤ ((n : ℝ) ^ 4) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hn (by norm_num)
  have hMulEqMulLeMulOfNonnegLeft_4 : (κ : ℝ) * N ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := by
    calc (κ : ℝ) * N = (κ : ℝ) * N * 1 := by ring
      _ ≤ (κ : ℝ) * N * (((n : ℝ) + 1) * n * Real.log n) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (κ : ℝ) * N * (n + 1) * n * Real.log n := by ring
  have hB : Real.sqrt N * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤
      Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      Real.sq_sqrt (mul_nonneg hε0.le (Nat.cast_nonneg κ))]
    calc (N : ℝ) * ((n : ℝ) ^ 3) ^ 2 * (ε * κ) = ((n : ℝ) ^ 6 * ε) * ((κ : ℝ) * N) := by ring
      _ ≤ 1 * ((κ : ℝ) * N) := mul_le_mul_of_nonneg_right h6Impl (by positivity)
      _ ≤ _ := by rw [one_mul]; exact hMulEqMulLeMulOfNonnegLeft_4
  have hNX : (N : ℝ) ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := by
    have : (1 : ℝ) ≤ κ * (((n : ℝ) + 1) * n * Real.log n) := one_le_mul_of_one_le_of_one_le hk hq
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * ((κ : ℝ) * (((n : ℝ) + 1) * n * Real.log n)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (κ : ℝ) * N * (n + 1) * n * Real.log n := by ring
  have hC' : Real.sqrt N * (C * ResidueFamilyEstimates.oneInProof sc 9) ≤ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    calc Real.sqrt N * (C * ResidueFamilyEstimates.oneInProof sc 9) ≤ Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) * (C * 1) :=
          mul_le_mul (Real.sqrt_le_sqrt hNX) (mul_le_mul_of_nonneg_left H.oneBound_59 hC.le)
            (mul_nonneg hC.le H.valueNonneg_13) (Real.sqrt_nonneg _)
      _ = C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by ring
  calc Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9))
      = Real.sqrt N * Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
        C * (Real.sqrt N * (n : ℝ) ^ 3 * Real.sqrt (ε * κ)) + Real.sqrt N * (C * ResidueFamilyEstimates.oneInProof sc 9) := by ring
    _ ≤ Real.sqrt (2 * C₀ + 10) * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) +
        C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) +
        C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) :=
      add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hB hC.le)) hC'
    _ = sqrtInProof_16 C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by unfold sqrtInProof_16; ring

theorem oneLeSqrt_4 : 1 ≤ Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) := by
  have hk := H.oneBound_55
  have hn := H.nBound
  have hl : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg H.oneBound_233
  have h1 : 1 ≤ Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) := by
    rw [Real.one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hk (by linarith)) hn) (by linarith)
  have h2 : 0 ≤ C * n ^ 3 * Real.sqrt (ε * κ) :=
    mul_nonneg (mul_nonneg H.hC.le (by positivity)) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ C * ResidueFamilyEstimates.oneInProof sc 9 := mul_nonneg H.hC.le H.valueNonneg_13
  have h4 : 0 ≤ C * sc.T ^ (-(49 / 50 : ℝ)) :=
    mul_nonneg H.hC.le (Real.rpow_nonneg (by linarith [H.oneBound_69]) _)
  linarith

theorem exceptionalLeLogHeight : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log subringInProof_13 + n + Real.log ((κ : ℝ) * n))) +
    sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
    sqrtInProof_13 C₀ C addSubgroupLam * h * ((κ : ℝ) * N * (n + 1)) * n ^ 2 * Real.log n := by
  have listHeightLog : (0 : ℝ) ≤ h := by linarith [H.oneLeH]
  have hC := H.hC
  have hk := H.oneBound_55
  have hn := H.nBound
  have hl := H.oneLeLog_28
  have hN := H.idealBound_16
  have h3 : 0 < rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam := by unfold rpowLeOneOfOneLeOfNonpos; have := abs_nonneg addSubgroupLam; linarith [H.hC₀]
  have hM1 : (1 : ℝ) ≤ (κ : ℝ) * N * (n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hN) (by linarith)
  have hW : (1 : ℝ) ≤ (κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hn)) hl
  have hP : 0 ≤ C * h * ((κ : ℝ) * N * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le listHeightLog) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log subringInProof_13 + n + Real.log ((κ : ℝ) * n))) ≤
      C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log subringInProof_13 + n + Real.log ((κ : ℝ) * n)))
        = C * h * ((κ : ℝ) * N * (n + 1)) * n * (Real.log subringInProof_13 + n + Real.log ((κ : ℝ) * n)) := by ring
      _ ≤ C * h * ((κ : ℝ) * N * (n + 1)) * n * (rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * n * Real.log n) :=
        mul_le_mul_of_nonneg_left H.logBound_246 hP
      _ = C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by ring
  have s2 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 1 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by
    rw [one_mul]; exact H.logLeH_3.trans (le_mul_of_one_le_right listHeightLog hW)
  have hZImpl : 0 ≤ h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n) := mul_nonneg listHeightLog (by linarith)
  have hc : C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam + 1 ≤ sqrtInProof_13 C₀ C addSubgroupLam := by unfold sqrtInProof_13; nlinarith [sq_nonneg (sqrtInProof_16 C₀ C)]
  calc _ ≤ C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) +
        1 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := add_le_add s1 s2
    _ = (C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam + 1) * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by ring
    _ ≤ sqrtInProof_13 C₀ C addSubgroupLam * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := mul_le_mul_of_nonneg_right hc hZImpl
    _ = _ := by ring

theorem logLeN_10 : sqrtInProof_19 C₀ C ϑ B * Real.log n ≤ n := by
  have hC := H.hC
  have hb : 0 ≤ |B| / ϑ := div_nonneg (abs_nonneg B) H.hValuePos_4.le
  have hs2Impl := Real.sqrt_nonneg (2 * C₀ + 10)
  have h4 : 0 ≤ sqrtInProof_19 C₀ C ϑ B := by
    unfold sqrtInProof_19 sqrtInProof_16; exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hn0Impl : (0 : ℝ) ≤ n := H.nStrictBound.le
  have differentiableOnEqExp : Real.log n ≤ 2 * Real.sqrt n := by
    have := Real.log_le_rpow_div hn0Impl (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]; linarith
  have hs : 2 * sqrtInProof_19 C₀ C ϑ B ≤ Real.sqrt n := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have := H.hltImpl; nlinarith
  calc sqrtInProof_19 C₀ C ϑ B * Real.log n ≤ sqrtInProof_19 C₀ C ϑ B * (2 * Real.sqrt n) := mul_le_mul_of_nonneg_left differentiableOnEqExp h4
    _ = (2 * sqrtInProof_19 C₀ C ϑ B) * Real.sqrt n := by ring
    _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = n := Real.mul_self_sqrt hn0Impl

theorem sqrtBound_4 : 10 * Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1) * Real.log sc.T ≤
    (n : ℝ) ^ 2 * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
  have hN := H.idealBound_16
  have hn := H.nBound
  have hk := H.oneBound_55
  have hC := H.hC
  have hM1 : (N : ℝ) ≤ (κ : ℝ) * N * (n + 1) := by
    calc (N : ℝ) = 1 * N * 1 := by ring
      _ ≤ (κ : ℝ) * N * (n + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity)) (by linarith) (by norm_num) (by positivity)
  have hM0Impl : (0 : ℝ) ≤ (κ : ℝ) * N * (n + 1) := by positivity
  have e1 : Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) =
      Real.sqrt ((κ : ℝ) * N * (n + 1)) * Real.sqrt (n * Real.log n) := by
    rw [← Real.sqrt_mul hM0Impl]; congr 1; ring
  have hnl : Real.sqrt (n * Real.log n) ≤ n :=
    calc Real.sqrt (n * Real.log n) ≤ Real.sqrt ((n : ℝ) * n) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left H.logLeN_3 (by linarith))
      _ = n := Real.sqrt_mul_self (by linarith)
  have hY0Impl : 0 ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) := Real.sqrt_nonneg _
  have hNLePow_3 : Real.sqrt N ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) := Real.sqrt_le_sqrt hM1
  have ho : C * sc.T ^ (-(49 / 50 : ℝ)) ≤ C := by
    have : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos H.oneBound_69 (by norm_num)
    nlinarith
  have hONonneg_2 : 0 ≤ C * sc.T ^ (-(49 / 50 : ℝ)) :=
    mul_nonneg hC.le (Real.rpow_nonneg (by linarith [H.oneBound_69]) _)
  have h2 : 0 ≤ sqrtInProof_16 C₀ C := by unfold sqrtInProof_16; have := Real.sqrt_nonneg (2 * C₀ + 10); linarith
  have a1 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9)) ≤
      sqrtInProof_16 C₀ C * (Real.sqrt ((κ : ℝ) * N * (n + 1)) * n) := by
    refine H.sqrtBound_5.trans ?_
    rw [e1]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnl hY0Impl) h2
  have a2 : Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ)) + 1) ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) * (C + 1) :=
    mul_le_mul hNLePow_3 (by linarith) (by linarith) hY0Impl
  have a3 : Real.sqrt ((κ : ℝ) * N * (n + 1)) * (C + 1) ≤ (C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C + 1) hY0Impl) (by linarith : (0 : ℝ) ≤ n - 1)]
  have hmainImpl : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1) ≤
      (sqrtInProof_16 C₀ C + C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
    have := add_le_add a1 a2
    nlinarith
  have hValueNonneg_49 : 0 ≤ Real.log sc.T := Real.log_nonneg H.oneBound_69
  have hK : 10 * (sqrtInProof_16 C₀ C + C + 1) * Real.log sc.T ≤ n := by
    have hp : 0 ≤ 10 * (sqrtInProof_16 C₀ C + C + 1) := by linarith
    have hAlgebraMapNeZero : 0 ≤ Real.log n := by linarith [H.oneLeLog_28]
    calc 10 * (sqrtInProof_16 C₀ C + C + 1) * Real.log sc.T ≤ 10 * (sqrtInProof_16 C₀ C + C + 1) * (|B| / ϑ * Real.log n) :=
          mul_le_mul_of_nonneg_left H.logBound_34 hp
      _ ≤ 10 * (sqrtInProof_16 C₀ C + C + 1) * ((|B| / ϑ + 1) * Real.log n) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hp
      _ = sqrtInProof_19 C₀ C ϑ B * Real.log n := by unfold sqrtInProof_19; ring
      _ ≤ n := H.logLeN_10
  calc _ = 10 * Real.log sc.T * (Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
        (C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1)) := by ring
    _ ≤ 10 * Real.log sc.T * ((sqrtInProof_16 C₀ C + C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1))) :=
        mul_le_mul_of_nonneg_left hmainImpl (by linarith)
    _ = (10 * (sqrtInProof_16 C₀ C + C + 1) * Real.log sc.T) * (n * Real.sqrt ((κ : ℝ) * N * (n + 1))) := by ring
    _ ≤ n * (n * Real.sqrt ((κ : ℝ) * N * (n + 1))) :=
        mul_le_mul_of_nonneg_right hK (mul_nonneg (by linarith) hY0Impl)
    _ = (n : ℝ) ^ 2 * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by ring

theorem logLeMax : Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ))) + 1 / sc.T ≤ sc.T ^ (-(4 / 5 : ℝ)) := by
  have hT := H.oneBound_69
  have hT0Impl : 0 < sc.T := by linarith
  have hC := H.hC
  have hN : (N : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith [H.mulLePow_46, H.idealBound_16]
  have hsN : Real.sqrt N ≤ sc.T ^ (1 / 200 : ℝ) := by
    calc Real.sqrt N ≤ Real.sqrt (sc.T ^ (1 / 100 : ℝ)) := Real.sqrt_le_sqrt hN
      _ = sc.T ^ (1 / 200 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]; norm_num
  have e1 : sc.T ^ (1 / 200 : ℝ) * sc.T ^ (-(49 / 50 : ℝ)) = sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [← Real.rpow_add hT0Impl]; norm_num
  have e2 : 1 / sc.T ≤ sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have e3Impl : sc.T ^ (-(4 / 5 : ℝ)) = sc.T ^ (7 / 40 : ℝ) * sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [← Real.rpow_add hT0Impl]; norm_num
  have hcomapImpl : C + 1 ≤ sc.T ^ (7 / 40 : ℝ) :=
    H.hxC.trans (Real.rpow_le_rpow (by linarith [H.oneLeX]) H.xBound_13 (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(39 / 40 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have hq : 0 ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  calc Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ))) + 1 / sc.T
      ≤ sc.T ^ (1 / 200 : ℝ) * (C * sc.T ^ (-(49 / 50 : ℝ))) + sc.T ^ (-(39 / 40 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hsN (mul_nonneg hC.le hq)) e2
    _ = (C + 1) * sc.T ^ (-(39 / 40 : ℝ)) := by rw [← e1]; ring
    _ ≤ sc.T ^ (7 / 40 : ℝ) * sc.T ^ (-(39 / 40 : ℝ)) := mul_le_mul_of_nonneg_right hcomapImpl hp
    _ = sc.T ^ (-(4 / 5 : ℝ)) := e3Impl.symm

theorem filterLeDist_2 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9)) ≤
    Real.sqrt (sqrtInProof_13 C₀ C addSubgroupLam * ((κ : ℝ) * N * (n + 1)) * n * Real.log n) := by
  refine H.sqrtBound_5.trans ?_
  have hC := H.hC
  have h2 : 0 ≤ sqrtInProof_16 C₀ C := by unfold sqrtInProof_16; have := Real.sqrt_nonneg (2 * C₀ + 10); linarith
  have hAlgebraMapNeZero : 0 ≤ Real.log n := by linarith [H.oneLeLog_28]
  have hClosedBallMembership : 0 ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := mul_nonneg (by positivity) hAlgebraMapNeZero
  have h3 : 0 < rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam := by unfold rpowLeOneOfOneLeOfNonpos; have := abs_nonneg addSubgroupLam; linarith [H.hC₀]
  have hc : sqrtInProof_16 C₀ C ^ 2 ≤ sqrtInProof_13 C₀ C addSubgroupLam := by
    unfold sqrtInProof_13; have := mul_pos hC h3; linarith
  calc sqrtInProof_16 C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n)
      = Real.sqrt (sqrtInProof_16 C₀ C ^ 2 * ((κ : ℝ) * N * (n + 1) * n * Real.log n)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
    _ ≤ Real.sqrt (sqrtInProof_13 C₀ C addSubgroupLam * ((κ : ℝ) * N * (n + 1) * n * Real.log n)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc hClosedBallMembership)
    _ = _ := by congr 1; ring

theorem sqrtLePow_6 : (C * n ^ 3 * Real.sqrt (ε * κ) + C * ResidueFamilyEstimates.oneInProof sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) ≤
    (n : ℝ) ^ (-C₀) := by
  have hk := H.oneBound_55
  have hn := H.nBound
  have hC := H.hC
  have hε0 := H.valuePos_101
  have hr := H.powPos_10
  have hr1 := H.matrixZModLeOne
  have heq := H.infinitePlaceUnits
  have hnCImpl := H.hnCImpl
  obtain ⟨ρ, hρ⟩ : ∃ ρ, (n : ℝ) ^ (-C₀) = ρ := ⟨_, rfl⟩
  rw [hρ] at heq hr hr1 ⊢
  have hM : 0 < Real.sqrt ((κ : ℝ) * (n + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hLogFactorial : (κ : ℝ) ≤ κ * (n + 1) := le_mul_of_one_le_right (Nat.cast_nonneg κ) (by linarith)
  have a1 : Real.sqrt (ε * κ) ≤ Real.sqrt ε * Real.sqrt ((κ : ℝ) * (n + 1)) := by
    rw [← Real.sqrt_mul hε0.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLogFactorial hε0.le)
  have a2 : ε⁻¹ ≤ Real.sqrt ((κ : ℝ) * (n + 1)) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    linarith [H.powBoundInProof_265]
  have hLeTransIdentity : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos H.nStrictBound 4
  have hPolynomialIdentity_3 : Real.sqrt ε = ρ / (n : ℝ) ^ 4 := by
    rw [heq, Real.sqrt_sq (div_nonneg hr.le hLeTransIdentity.le)]
  have c0 : C * (n : ℝ) ^ 3 * (ρ / (n : ℝ) ^ 4) ≤ ρ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hLeTransIdentity (by norm_num)]
    have : (2 * C) * ((n : ℝ) ^ 3 * ρ) ≤ n * ((n : ℝ) ^ 3 * ρ) :=
      mul_le_mul_of_nonneg_right hnCImpl (mul_pos (pow_pos H.nStrictBound 3) hr).le
    nlinarith
  have hPowEqMulLeMulOfNonnegLeft : (n : ℝ) ≤ ((n : ℝ) ^ 4) ^ 2 := by
    rw [← pow_mul]; exact le_self_pow₀ hn (by norm_num)
  have c1 : C * ε ≤ ρ / 2 := by
    rw [heq, div_pow, mul_div_assoc', div_le_div_iff₀ (pow_pos hLeTransIdentity 2) (by norm_num)]
    have p1 : ρ ^ 2 ≤ ρ := by nlinarith
    have p2 : C * ρ ^ 2 * 2 ≤ 2 * C * ρ := by nlinarith
    have p3Impl : 2 * C * ρ ≤ n * ρ := mul_le_mul_of_nonneg_right hnCImpl hr.le
    have primrecGtPair : (n : ℝ) * ρ ≤ ((n : ℝ) ^ 4) ^ 2 * ρ := mul_le_mul_of_nonneg_right hPowEqMulLeMulOfNonnegLeft hr.le
    linarith
  have b1Impl : C * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc C * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤ C * (n : ℝ) ^ 3 * (Real.sqrt ε * Real.sqrt ((κ : ℝ) * (n + 1))) :=
          mul_le_mul_of_nonneg_left a1 (mul_nonneg hC.le (by positivity))
      _ = (C * (n : ℝ) ^ 3 * (ρ / (n : ℝ) ^ 4)) * Real.sqrt ((κ : ℝ) * (n + 1)) := by rw [hPolynomialIdentity_3]; ring
      _ ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_right c0 hM.le
  have d1 : 1 ≤ ε * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε0.ne').symm
      _ ≤ ε * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_left a2 hε0.le
  have b2Impl : C * ResidueFamilyEstimates.oneInProof sc 9 ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc C * ResidueFamilyEstimates.oneInProof sc 9 ≤ C * 1 := mul_le_mul_of_nonneg_left H.oneBound_59 hC.le
      _ ≤ C * (ε * Real.sqrt ((κ : ℝ) * (n + 1))) := mul_le_mul_of_nonneg_left d1 hC.le
      _ = (C * ε) * Real.sqrt ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_right c1 hM.le
  rw [div_le_iff₀ hM]
  linarith

end ArtinLSeries.Base.BaseRpowLeRpowTheory.LamLowDepData
