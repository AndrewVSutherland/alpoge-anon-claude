module

public import P.BoxTileEstimates.ModulusFrames.Frame

@[expose] public section

noncomputable section

namespace ArtinLSeries.SqrtFrameTheory.OneLeMulOfOneLeOfOneLeSqrtTheory.SqrtOneDivInvEqMulTheory

theorem sqrtNonneg {T S z M R : ℝ} (hz : 10 ^ 6 ≤ z) (hCoeffMemS : z ≤ S) (hST : S ^ 40 ≤ T) (hM1 : 1 ≤ M)
    (hLogLePow_14 : M ≤ S * T ^ (1 / 10 : ℝ)) (hR1 : 1 ≤ R) (hRT : R ≤ T) :
    0 ≤ S ^ 10 * (20 * Real.sqrt (3 * z * M) * (1 + Real.log (Real.sqrt (3 * z * M) / (1 / (4 * T * S ^ 10))))) ∧
      2 * (R + S ^ 10 * (20 * Real.sqrt (3 * z * M) * (1 + Real.log (Real.sqrt (3 * z * M) / (1 / (4 * T * S ^ 10))))) + 4) ≤ 4 * T ^ 2 ∧
      2 * (R + S ^ 10 * (20 * Real.sqrt (3 * z * M) * (1 + Real.log (Real.sqrt (3 * z * M) / (1 / (4 * T * S ^ 10))))) + 4) + 1 ≤ 2 * R + S ^ 11 * Real.sqrt M * Real.log T := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (1 / 40 : ℝ) := ⟨_, rfl⟩
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have coefficientNormInProof : 1 ≤ T := le_trans (one_le_pow₀ hS1) hST
  have hT0Impl : 0 < T := by linarith
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hLogFinrankIdentity : u ^ 40 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have h10Impl : T ^ (1 / 10 : ℝ) = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hST' : S ^ 40 ≤ u ^ 40 := by rw [hLogFinrankIdentity]; exact hST
  have factInProof_2 : S ≤ u := (pow_le_pow_iff_left₀ hS0.le hu0 (by norm_num)).mp hST'
  have hu1 : 1 ≤ u := by linarith
  have hLogEqLeTrans : 1 ≤ Real.log u := by
    by_contra H
    push_neg at H
    have h1 := Real.exp_lt_exp.mpr H
    rw [Real.exp_log (by linarith)] at h1
    linarith [Real.exp_one_lt_d9]
  have hLogEqLogLeSubOneOfPos_3 : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos (show 0 < u by linarith)]
  have hLogBound_37 : Real.log T = 40 * Real.log u := by
    rw [← hLogFinrankIdentity, Real.log_pow]; push_cast; ring
  have hPowIdentity_286 : M ≤ S * u ^ 4 := by rw [← h10Impl]; exact hLogLePow_14
  have hCardIdentity_13 : M ≤ (u ^ 3) ^ 2 := by
    calc M ≤ S * u ^ 4 := hPowIdentity_286
      _ ≤ u * u ^ 4 := by gcongr
      _ = u ^ 5 := by ring
      _ ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
      _ = (u ^ 3) ^ 2 := by ring
  have hOneLeSM : Real.sqrt M ≤ u ^ 3 := by
    have h1 := Real.sqrt_le_sqrt hCardIdentity_13
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hSqrtEqBy_11 : 1 ≤ Real.sqrt M := by
    have h1 := Real.sqrt_le_sqrt hM1
    rwa [Real.sqrt_one] at h1
  have heightLeFinrank : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt (by linarith)
  have hOneLeSz : 1000 ≤ Real.sqrt z := by
    have h1 : Real.sqrt ((1000 : ℝ) ^ 2) ≤ Real.sqrt z := Real.sqrt_le_sqrt (by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hSqrtIdentity_17 : Real.sqrt z ≤ S / 1000 := by nlinarith
  have hEquivIdentity : Real.sqrt 3 ≤ 2 := by
    have h1 : Real.sqrt 3 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hr : Real.sqrt (3 * z * M) = Real.sqrt 3 * Real.sqrt z * Real.sqrt M := by
    rw [Real.sqrt_mul (by positivity) M, Real.sqrt_mul (by norm_num) z]
  have hrle : Real.sqrt (3 * z * M) ≤ 2 * (S / 1000) * Real.sqrt M := by
    rw [hr]; gcongr
  have hr1 : 1 ≤ Real.sqrt (3 * z * M) := by
    have h1 : Real.sqrt 1 ≤ Real.sqrt (3 * z * M) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_one] at h1
  have hruImpl : Real.sqrt (3 * z * M) ≤ u ^ 4 := by
    calc Real.sqrt (3 * z * M) ≤ 2 * (S / 1000) * Real.sqrt M := hrle
      _ ≤ u * u ^ 3 := mul_le_mul (by linarith) hOneLeSM (by positivity) hu0
      _ = u ^ 4 := by ring
  have hrS : S ^ 10 * (20 * Real.sqrt (3 * z * M)) ≤ S ^ 11 * Real.sqrt M / 25 := by
    calc S ^ 10 * (20 * Real.sqrt (3 * z * M)) ≤ S ^ 10 * (20 * (2 * (S / 1000) * Real.sqrt M)) := by gcongr
      _ = S ^ 11 * Real.sqrt M / 25 := by ring
  have hMvPolynomialIdentity_6 : Real.sqrt (3 * z * M) / (1 / (4 * T * S ^ 10)) = Real.sqrt (3 * z * M) * (4 * T * S ^ 10) := by
    rw [one_div, div_inv_eq_mul]
  rw [hMvPolynomialIdentity_6]
  have hk1Impl : 1 ≤ 4 * T * S ^ 10 := by
    have h1 : 1 ≤ S ^ 10 := one_le_pow₀ hS1
    nlinarith
  have hA1 : 1 ≤ Real.sqrt (3 * z * M) * (4 * T * S ^ 10) := one_le_mul_of_one_le_of_one_le hr1 hk1Impl
  have hYMembership : Real.sqrt (3 * z * M) * (4 * T * S ^ 10) ≤ u ^ 80 := by
    have h4 : (4 : ℝ) ≤ u ^ 26 := le_trans (by linarith) (le_self_pow₀ hu1 (by norm_num))
    calc Real.sqrt (3 * z * M) * (4 * T * S ^ 10) ≤ u ^ 4 * (4 * u ^ 40 * u ^ 10) := by
          rw [hLogFinrankIdentity]; gcongr
      _ = 4 * u ^ 54 := by ring
      _ ≤ u ^ 26 * u ^ 54 := by gcongr
      _ = u ^ 80 := by ring
  have hL0Impl : 0 ≤ Real.log (Real.sqrt (3 * z * M) * (4 * T * S ^ 10)) := Real.log_nonneg hA1
  have hLogEqBy_233 : Real.log (Real.sqrt (3 * z * M) * (4 * T * S ^ 10)) ≤ 80 * Real.log u := by
    have h1 := Real.log_le_log (by linarith) hYMembership
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hX1 : S ^ 10 * (20 * Real.sqrt (3 * z * M) * (1 + Real.log (Real.sqrt (3 * z * M) * (4 * T * S ^ 10)))) ≤
      81 / 25 * (S ^ 11 * Real.sqrt M * Real.log u) := by
    calc S ^ 10 * (20 * Real.sqrt (3 * z * M) * (1 + Real.log (Real.sqrt (3 * z * M) * (4 * T * S ^ 10)))) =
          (S ^ 10 * (20 * Real.sqrt (3 * z * M))) * (1 + Real.log (Real.sqrt (3 * z * M) * (4 * T * S ^ 10))) := by
          ring
      _ ≤ (S ^ 11 * Real.sqrt M / 25) * (81 * Real.log u) :=
          mul_le_mul hrS (by linarith) (by linarith) (by positivity)
      _ = 81 / 25 * (S ^ 11 * Real.sqrt M * Real.log u) := by ring
  have hW1Impl : 1 ≤ S ^ 11 * Real.sqrt M * Real.log u :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS1) hSqrtEqBy_11) hLogEqLeTrans
  have hIsUnitEqBy : S ^ 11 * Real.sqrt M * Real.log u ≤ u ^ 15 := by
    calc S ^ 11 * Real.sqrt M * Real.log u ≤ u ^ 11 * u ^ 3 * u :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ hS0.le factInProof_2 11) hOneLeSM (by positivity) (by positivity)) hLogEqLogLeSubOneOfPos_3
            (by linarith) (by positivity)
      _ = u ^ 15 := by ring
  have hPowEqOneLePow_46 : 10 * u ^ 15 ≤ T ^ 2 := by
    have hPowEqOneLeMulOfOneLeOfOneLe : (10 : ℝ) ≤ u ^ 65 := le_trans (by linarith) (le_self_pow₀ hu1 (by norm_num))
    rw [← hLogFinrankIdentity]
    calc 10 * u ^ 15 ≤ u ^ 65 * u ^ 15 := by gcongr
      _ = (u ^ 40) ^ 2 := by ring
  have hTBound_2 : 100 ≤ T := le_trans (by linarith) (le_trans (le_self_pow₀ hS1 (by norm_num)) hST)
  have hTT : 4 * T + 8 ≤ T ^ 2 := by nlinarith
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith)), ?_, ?_⟩
  · linarith [hX1, hIsUnitEqBy, hPowEqOneLePow_46, hTT, hRT]
  · rw [hLogBound_37]
    linarith [hX1, hW1Impl]

end ArtinLSeries.SqrtFrameTheory.OneLeMulOfOneLeOfOneLeSqrtTheory.SqrtOneDivInvEqMulTheory

end
