module
public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsNeZeroInjective2
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeErr
public import P.BoxTileEstimates.ShearedBoxEstimates.PowLeCoeffCondition
public import P.BoxTileEstimates.ShearedBoxEstimates.RangeIoiEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepConst
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.ResidueGeometry.UnipotentAveraging.DistBound
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory.DivLtDivOfPosRightSqrtOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem stepIdentityStepBoundGe {A : ArithmeticGaussianGeometry} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : StepCondition u (R / t)) : (t • u).truncate (R : ℝ≥0) = t • u := by
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply L2Filtration.ext
  funext a
  rw [L2Filtration.stepIdentity, L2Filtration.stepBoundInProof (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ ht0Impl, neg_mul, div_mul_cancel₀ _ ht0Impl.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) ht0Impl

theorem distLeOne {A : ArithmeticGaussianGeometry} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : StepCondition u (R / t)) (hud : dist u x ≤ o) :
    dist (BinaryForms.roundedTruncation R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : totalRank (A.M.Sub Unit) = 1 := subEqOne A
  have eRImpl : dist ((t • x).truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R (t • x)) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • x).truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).truncate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [stepIdentityStepBoundGe ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • x).truncate (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
    have h3 := dist_triangle ((t • x).truncate (R : ℝ≥0)) (t • u) (t • x)
    linarith [dist_comm (t • u) (t • x)]
  have h3 := dist_triangle (BinaryForms.roundedTruncation R (t • x)) ((t • x).truncate (R : ℝ≥0)) (t • x)
  linarith [dist_comm (BinaryForms.roundedTruncation R (t • x)) ((t • x).truncate (R : ℝ≥0))]

theorem coefficientNormLeTransLe {c : ℕ} (hc : 1 ≤ c) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hR : ParWidthFactorialBoundTestData c sc g) {Θ : ℝ}
    (logInProof_149 : Real.log (g.β * sc.T) ≤ Θ) (logInProof_151 : sc.n * Real.log sc.Y ≤ Θ) : 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ := by
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBound_2
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
    linarith
  have hBaseIdentity_4 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.oneLeLog_8
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith

theorem addLePow_149 (c : ℕ) (hc : 20 ≤ c) : 10 * c + 116 ≤ 2 ^ (c - 1) := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h : 2 ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
      ring
    rw [h]
    omega

theorem addLePow_104 {c : ℕ} (hc : 20 ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) :
    (10 * (c : ℝ) + 116) * Θ ≤ Θ ^ c := by
  have h1 : (10 * (c : ℝ) + 116) ≤ 2 ^ (c - 1) := by exact_mod_cast addLePow_149 c hc
  have h2 : (2 : ℝ) ^ (c - 1) ≤ Θ ^ (c - 1) := pow_le_pow_left₀ (by norm_num) hΘ _
  have h3 : Θ ^ c = Θ ^ (c - 1) * Θ := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h3]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith)

theorem xLeY_4 {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  push_neg at hc
  nlinarith

set_option maxHeartbeats 800000 in
theorem aLeMatrix {k σ s T sq dg P n hi M Θ matrixInProof_11 L2 a : ℝ} (hk : 3 ≤ k) (hσ1 : 1 ≤ σ) (hs0 : 0 ≤ s)
    (hSBound_9 : s ≤ σ) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M) (hP0 : 0 ≤ P) (hn : n ≤ Θ) (hn0Impl : 0 ≤ n)
    (hΘ : 2 ≤ Θ) (hcR : 0 ≤ matrixInProof_11) (hL0Impl : 0 ≤ L2) (hL1Impl : L2 ≤ 1) (hsq : sq ≤ M * n)
    (torsionPoints : -(M * n * hi) ≤ dg) (hhi : 0 ≤ hi) (h4 : 4 * hi ≤ k * σ) (ha : 0 ≤ a)
    (infinitePlaceInProof_44 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      matrixInProof_11 * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    a ≤ (matrixInProof_11 + 5) * M * Θ := by
  have algebraMapInProof_146 : 0 ≤ σ := by linarith
  have hK0 : 0 < k * σ := mul_pos (by linarith) (by linarith)
  have hK2 : 0 ≤ (k * σ) ^ 2 := sq_nonneg _
  have hM0Impl : 0 ≤ M := by linarith
  have hMaxEqMaxLe : M * n ≤ M * Θ := mul_le_mul_of_nonneg_left hn hM0Impl
  have hMulEqMulNonneg_79 : 0 ≤ M * n := mul_nonneg hM0Impl hn0Impl
  have t1 : k ^ 2 * σ ^ 2 * sq ≤ (k * σ) ^ 2 * (M * Θ) := by
    have h := mul_le_mul_of_nonneg_left (hsq.trans hMaxEqMaxLe) hK2
    calc k ^ 2 * σ ^ 2 * sq = (k * σ) ^ 2 * sq := by ring
      _ ≤ _ := h
  have t2 : -(2 * k * σ * dg) ≤ (k * σ) ^ 2 * (M * Θ) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left torsionPoints (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h2 : M * n * hi ≤ M * n * (k * σ / 4) := mul_le_mul_of_nonneg_left (by linarith) hMulEqMulNonneg_79
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h5 := mul_le_mul_of_nonneg_left hMaxEqMaxLe hK2
    linarith
  have t3Impl : 2 * P * n * hi ^ 2 * L2 ≤ (k * σ) ^ 2 * (M * Θ) / 8 := by
    have hh1Impl : hi ≤ k * σ / 4 := by linarith
    have hh : hi ^ 2 ≤ (k * σ) ^ 2 / 16 := by linarith [mul_le_mul hh1Impl hh1Impl hhi (by linarith)]
    have hSumMemRange : P * n ≤ M * Θ := mul_le_mul hP hn hn0Impl (by linarith)
    have hMulEqBy_275 : P * n * L2 ≤ M * Θ := by
      linarith [mul_le_of_le_one_right (mul_nonneg hP0 hn0Impl) hL1Impl]
    have hPowEqPowPos_4 : 0 ≤ P * n * L2 := mul_nonneg (mul_nonneg hP0 hn0Impl) hL0Impl
    have h := mul_le_mul (by linarith : 2 * (P * n * L2) ≤ 2 * (M * Θ)) hh (sq_nonneg hi) (by linarith [mul_nonneg hM0Impl (by linarith : (0 : ℝ) ≤ Θ)])
    linarith
  have hX : k ^ 2 * σ * s ≤ (k * σ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hSBound_9 (mul_nonneg (sq_nonneg k) algebraMapInProof_146)]
  have hcoefImpl : 0 ≤ matrixInProof_11 * (M ^ 2 * Θ + 1) := mul_nonneg hcR (by linarith [mul_nonneg (sq_nonneg M) (by linarith : (0 : ℝ) ≤ Θ)])
  have univPiFinset := mul_le_mul_of_nonneg_left hX hcoefImpl
  have ltOfLeOfNeSubAddCancel : k ^ 2 * σ * (σ / T) ≤ (k * σ) ^ 2 := by
    have h1 : σ / T ≤ σ := div_le_self algebraMapInProof_146 hT
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg k) algebraMapInProof_146)
    linarith
  have hV : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) hM0Impl]
  have hPowEqBy_334 : M ^ 2 * Θ ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (1 : ℝ) ≤ Θ)) (sq_nonneg M)]
  have hV2 : 2 * (M * Θ) ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hV (by linarith : (0 : ℝ) ≤ M * Θ)]
  have hc : M * Θ * (13 / 8) + matrixInProof_11 * (M ^ 2 * Θ + 1) + 1 ≤ ((matrixInProof_11 + 5) * M * Θ) ^ 2 := by
    have e : ((matrixInProof_11 + 5) * M * Θ) ^ 2 = (matrixInProof_11 ^ 2 + 10 * matrixInProof_11 + 25) * (M * Θ) ^ 2 := by ring
    rw [e]
    have hV4 : 4 ≤ (M * Θ) ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hPowEqBy_334 hcR, mul_nonneg (sq_nonneg matrixInProof_11) (sq_nonneg (M * Θ)),
      mul_le_mul_of_nonneg_left hV4 hcR]
  have h5 := mul_le_mul_of_nonneg_left hc hK2
  have hsum : (k * σ * a) ^ 2 ≤ (k * σ * ((matrixInProof_11 + 5) * M * Θ)) ^ 2 := by
    linarith [infinitePlaceInProof_44, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, h5]
  have hb0Impl : 0 ≤ k * σ * ((matrixInProof_11 + 5) * M * Θ) := by
    have : 0 ≤ (matrixInProof_11 + 5) * M * Θ := mul_nonneg (mul_nonneg (by linarith) hM0Impl) (by linarith)
    exact mul_nonneg hK0.le this
  have h6Impl := xLeY_4 hb0Impl hsum
  exact le_of_mul_le_mul_left h6Impl hK0

set_option maxHeartbeats 800000 in
theorem powBoundInProof_783 {k σ s T sq dg P n hi M Θ matrixInProof_11 frameInProof_99 L2 a b F : ℝ}
    (hk : 0 ≤ k) (sizedInProof_31 : σ = s * s) (hs : 1 ≤ s) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M)
    (hP0 : 0 ≤ P) (hn : n ≤ Θ) (hn0Impl : 0 ≤ n) (hΘ : 2 ≤ Θ) (hcR : 0 ≤ matrixInProof_11) (hL0Impl : 0 ≤ L2) (hL1Impl : L2 ≤ 1)
    (hb : b = (matrixInProof_11 + 5) * M * Θ) (hQ : (10 * matrixInProof_11 + 116) * Θ ≤ frameInProof_99) (hF0 : 0 ≤ F)
    (hF : F ≤ k * σ * a + k * (4 + 5 * (σ / T))) (hab : a ≤ b)
    (infinitePlaceInProof_44 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      matrixInProof_11 * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    F ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg +
      frameInProof_99 * M * (hi ^ 2 + M * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) := by
  have hs0 : 0 ≤ s := by linarith
  have hσ1 : 1 ≤ σ := by rw [sizedInProof_31]; exact one_le_mul_of_one_le_of_one_le hs hs
  have algebraMapInProof_146 : 0 ≤ σ := by linarith
  have hT0Impl : 0 < T := by linarith
  have hM0Impl : 0 ≤ M := by linarith
  have hu0 : 0 ≤ σ / T := div_nonneg algebraMapInProof_146 hT0Impl.le
  have hHcontIdentity : σ / T ≤ σ := div_le_self algebraMapInProof_146 hT
  have hb0Impl : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg (mul_nonneg (by linarith) hM0Impl) (by linarith)
  have hk2Impl : 0 ≤ k ^ 2 := sq_nonneg k
  have hPowEqMulNonneg_28 : 0 ≤ k ^ 2 * σ := mul_nonneg hk2Impl algebraMapInProof_146
  have hClosedBallMembership : 0 ≤ k ^ 2 * σ * s := mul_nonneg hPowEqMulNonneg_28 hs0
  have hY0Impl : 0 ≤ k ^ 2 * σ * (σ / T) := mul_nonneg hPowEqMulNonneg_28 hu0
  have e1 : k ^ 2 * σ ≤ k ^ 2 * σ * s := le_mul_of_one_le_right hPowEqMulNonneg_28 hs
  have hSqrtEqOneLeSqrt_4 : 1 ≤ σ * s := one_le_mul_of_one_le_of_one_le hσ1 hs
  have e2 : k ^ 2 ≤ k ^ 2 * σ * s := by linarith [mul_le_mul_of_nonneg_left hSqrtEqOneLeSqrt_4 hk2Impl]
  have e3Impl : k ^ 2 * (σ / T) ≤ k ^ 2 * σ * (σ / T) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hk2Impl hσ1) hu0
  have e4 : k ^ 2 * (σ / T) ^ 2 ≤ k ^ 2 * σ * (σ / T) := by
    have h : (σ / T) ^ 2 ≤ σ * (σ / T) := by linarith [mul_le_mul_of_nonneg_right hHcontIdentity hu0]
    linarith [mul_le_mul_of_nonneg_left h hk2Impl]
  have h1 : F ^ 2 ≤ (k * σ * a + k * (4 + 5 * (σ / T))) ^ 2 := pow_le_pow_left₀ hF0 hF 2
  have h2 : (k * σ * a) * (k * (4 + 5 * (σ / T))) ≤ (k * σ * b) * (k * (4 + 5 * (σ / T))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (mul_nonneg hk algebraMapInProof_146))
      (mul_nonneg hk (by linarith))
  have h3 := mul_le_mul_of_nonneg_left e1 hb0Impl
  have hMBound_10 : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) hM0Impl]
  have hM2 : 1 ≤ M ^ 2 := by linarith [mul_le_mul hM hM zero_le_one hM0Impl]
  have hPowEqMulLeMul_11 : 1 ≤ M ^ 2 * Θ := by linarith [mul_le_mul hM2 (by linarith : (1 : ℝ) ≤ Θ) zero_le_one (sq_nonneg M)]
  have hMulEqOne_2 : M * Θ ≤ M ^ 2 * Θ := by
    linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM0Impl hM) (by linarith : (0 : ℝ) ≤ Θ)]
  have c1 : 2 * P * n * L2 ≤ frameInProof_99 * M := by
    have hSumMemRange : P * n ≤ M * Θ := mul_le_mul hP hn hn0Impl (by linarith)
    have h := mul_le_mul_of_nonneg_right hQ hM0Impl
    linarith [mul_le_of_le_one_right (mul_nonneg hP0 hn0Impl) hL1Impl, mul_nonneg hcR (mul_nonneg hM0Impl (by linarith : (0 : ℝ) ≤ Θ))]
  have c2 : matrixInProof_11 * (M ^ 2 * Θ + 1) + 8 * b + 16 ≤ frameInProof_99 * M ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hQ (sq_nonneg M)
    rw [hb]
    linarith [mul_le_mul_of_nonneg_left hPowEqMulLeMul_11 hcR, mul_le_mul_of_nonneg_left hMulEqOne_2 hcR]
  have c3Impl : 10 * b + 66 ≤ frameInProof_99 * M := by
    have h := mul_le_mul_of_nonneg_right hQ hM0Impl
    rw [hb]
    linarith [mul_nonneg hcR (mul_nonneg hM0Impl (by linarith : (0 : ℝ) ≤ Θ))]
  have f1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg hi)
  have f2 := mul_le_mul_of_nonneg_right c2 hClosedBallMembership
  have f3Impl := mul_le_mul_of_nonneg_right c3Impl hY0Impl
  linarith [h1, h2, h3, infinitePlaceInProof_44, e2, e3Impl, e4, f1, f2, f3Impl]

end ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory.DivLtDivOfPosRightSqrtOneTheory
