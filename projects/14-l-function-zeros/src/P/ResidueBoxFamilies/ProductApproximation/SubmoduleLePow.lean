module

public import P.ResidueBoxFamilies.ProductApproximation.PowBound

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.MulLeOfLeOneLeftAddNonnegTheory

theorem powBoundInProof_858 {N h D Θ K n eeImpl l2Impl ε η S A b T q : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (hDle : D ≤ h * Θ)
    (hOneStrictBound_2 : 1 ≤ Θ) (hK0 : 0 ≤ K) (hK : 2 * K ≤ Θ) (hn0Impl : 0 ≤ n) (hNBound_8 : n ≤ Θ) (hS0 : 0 ≤ S)
    (hE : 100 ≤ eeImpl * l2Impl) (hMulBound_42 : eeImpl * l2Impl ≤ Θ) (hε0 : 0 ≤ ε) (hSubMemPow : ε ≤ 1 / 2) (hValueNonneg_21 : 0 ≤ η) (hOneBound_22 : η ≤ 1 / 10000)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (hLogBound_45 : N * Θ ^ 4 ≤ q ^ 51)
    (hT : 10 ^ 11 * q ^ 51 ≤ T ^ 2) :
    (N * D + h) - N * (h * S * (eeImpl * l2Impl - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (eeImpl * l2Impl) ^ 2 + 10 / (eeImpl * l2Impl)) ≤ h * T ^ 2 / 10 ^ 9 := by
  have inlInr : 0 ≤ N := by linarith
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hE0 : 0 ≤ eeImpl * l2Impl := by linarith
  have hHDvdAlgebraMap : 0 ≤ N * h := mul_nonneg inlInr hh.le
  have hinImpl : 20 * (ε + η) * n * (eeImpl * l2Impl) ^ 2 + 10 / (eeImpl * l2Impl) ≤ 41 * Θ ^ 3 := by
    have hNLtE : n * (eeImpl * l2Impl) ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul hNBound_8 (pow_le_pow_left₀ hE0 hMulBound_42 2) (sq_nonneg _) hFrameIdentity_4
    have hPowIdentity_72 : (ε + η) * (n * (eeImpl * l2Impl) ^ 2) ≤ n * (eeImpl * l2Impl) ^ 2 :=
      mul_le_of_le_one_left (mul_nonneg hn0Impl (sq_nonneg _)) (by linarith)
    have h10Impl : 10 / (eeImpl * l2Impl) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : Θ ≤ Θ ^ 3 := by simpa using pow_le_pow_right₀ hOneStrictBound_2 (show 1 ≤ 3 by norm_num)
    linarith
  have hLogEqAddNonneg : 0 ≤ 20 * (ε + η) * n * (eeImpl * l2Impl) ^ 2 + 10 / (eeImpl * l2Impl) :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) hn0Impl) (sq_nonneg _)) (div_nonneg (by norm_num) hE0)
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (eeImpl * l2Impl) ^ 2 + 10 / (eeImpl * l2Impl)) ≤ (Θ * N * h) * (41 * Θ ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) inlInr) hh.le) hinImpl hLogEqAddNonneg
      (mul_nonneg (mul_nonneg hFrameIdentity_4 inlInr) hh.le)
  have f1 : N * D ≤ N * h * Θ := by have := mul_le_mul_of_nonneg_left hDle inlInr; linarith
  have hByIdentity_281 : K * n * n ≤ Θ * Θ * Θ :=
    mul_le_mul (mul_le_mul (by linarith) hNBound_8 hn0Impl hFrameIdentity_4) hNBound_8 hn0Impl (mul_nonneg hFrameIdentity_4 hFrameIdentity_4)
  have pairIdentity_2 : N * h * (K * n * n) ≤ N * h * (Θ * Θ * Θ) := mul_le_mul_of_nonneg_left hByIdentity_281 hHDvdAlgebraMap
  have f5 : N * h * Θ ≤ N * h * Θ ^ 4 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hOneStrictBound_2 (show 1 ≤ 4 by norm_num)) hHDvdAlgebraMap
  have hPowEqMulLeMulOfNonnegLeft_18 : N * h * Θ ^ 3 ≤ N * h * Θ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)) hHDvdAlgebraMap
  have subgroupRelFderivIdentity : h ≤ N * h * Θ ^ 4 := by
    have : (1 : ℝ) ≤ N * Θ ^ 4 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hOneStrictBound_2)
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have subgroupRelFderivIdentity_2 : h * (N * Θ ^ 4) ≤ h * q ^ 51 := mul_le_mul_of_nonneg_left hLogBound_45 hh.le
  have mulOneMonomialIdentityGt : h * (10 ^ 11 * q ^ 51) ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left hT hh.le
  have hPowEqLeTrans_20 : 0 ≤ h * q ^ 51 := le_trans (mul_nonneg hh.le (mul_nonneg inlInr (pow_nonneg hFrameIdentity_4 _))) subgroupRelFderivIdentity_2
  have hSE : 0 ≤ N * h * S * (eeImpl * l2Impl) := mul_nonneg (mul_nonneg hHDvdAlgebraMap hS0) hE0
  linarith

theorem submoduleLePow_11 {N h D K n eeImpl l2Impl ε η S A b T submoduleInProof_23 : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (hK1 : 1 ≤ K) (hn1 : 1 ≤ n)
    (hε0 : 0 ≤ ε) (hE : 100 ≤ eeImpl * l2Impl) (mulNonneg_18 : η * (eeImpl * l2Impl) ^ 2 ≤ 1)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (hSubmoduleLeH : T ^ 6 * submoduleInProof_23 ≤ h) :
    (N * D + h) - N * (h * S * (eeImpl * l2Impl - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (eeImpl * l2Impl) ^ 2 + 10 / (eeImpl * l2Impl)) + T ^ 6 * submoduleInProof_23 ≤
      N * (D - h * S * eeImpl * l2Impl) + 1000 * h * K * N * (n ^ 2 + ε * n * (eeImpl * l2Impl) ^ 2) := by
  have inlInr : 0 ≤ N := by linarith
  have hn0Impl : 0 ≤ n := by linarith
  have hMulEqMulNonneg_63 : 0 ≤ K * N * h := mul_nonneg (mul_nonneg (by linarith) inlInr) hh.le
  have hinImpl : 20 * (ε + η) * n * (eeImpl * l2Impl) ^ 2 + 10 / (eeImpl * l2Impl) ≤ 20 * ε * n * (eeImpl * l2Impl) ^ 2 + 20 * n + 1 / 10 := by
    have h1 : η * (eeImpl * l2Impl) ^ 2 * n ≤ n := mul_le_of_le_one_left hn0Impl mulNonneg_18
    have h10Impl : 10 / (eeImpl * l2Impl) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (eeImpl * l2Impl) ^ 2 + 10 / (eeImpl * l2Impl)) ≤
      (K + K) * N * h * (20 * ε * n * (eeImpl * l2Impl) ^ 2 + 20 * n + 1 / 10) :=
    mul_le_mul_of_nonneg_left hinImpl (mul_nonneg (mul_nonneg (by linarith) inlInr) hh.le)
  have continuousLinearMapInProof : 0 ≤ K * N * h * (ε * n * (eeImpl * l2Impl) ^ 2) := mul_nonneg hMulEqMulNonneg_63 (mul_nonneg (mul_nonneg hε0 hn0Impl) (sq_nonneg _))
  have hn2 : n ≤ n ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have hSubmoduleIdentity_10 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have subgroupInProof_2 : K * N * h * n ≤ K * N * h * n ^ 2 := mul_le_mul_of_nonneg_left hn2 hMulEqMulNonneg_63
  have decayLog : K * N * h ≤ K * N * h * n ^ 2 := le_mul_of_one_le_right hMulEqMulNonneg_63 hSubmoduleIdentity_10
  have liftExistsNatGe : h ≤ K * N * h * n ^ 2 := by
    have : (1 : ℝ) ≤ K * N * n ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hN1) hSubmoduleIdentity_10
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have hByIdentity_281 : N * h * ((K * n) * (5 * n)) = 5 * (K * N * h * n ^ 2) := by ring
  linarith

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.MulLeOfLeOneLeftAddNonnegTheory
