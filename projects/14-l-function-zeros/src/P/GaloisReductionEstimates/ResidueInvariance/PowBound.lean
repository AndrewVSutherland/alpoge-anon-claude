module
public import P.GaloisReductionEstimates.ResidueInvariance.CurToExt

@[expose] public section

noncomputable section

namespace ArtinLSeries.ResidueInvariance.ZpowOneAddZpowPosTheory

theorem powBoundInProof_289 {T β a hi realInProof_3 e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ realInProof_3) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (realInProof_3 + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (realInProof_3 + T ^ (-8 : ℤ)) := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with hAlgebraMapEqEval
  have hClosedBallMembership : 0 < X := zpow_pos hT0Impl _
  have hPowEqOneLePow_3 : T ^ (-8 : ℤ) = T * X := by
    rw [hAlgebraMapEqEval, ← zpow_one_add₀ hT0Impl.ne']; norm_num
  have hNormLeT : T ^ 9 * X = 1 := by
    rw [hAlgebraMapEqEval, ← zpow_natCast, ← zpow_add₀ hT0Impl.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have hsTImpl : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt hT0Impl.le
    nlinarith
  rw [hPowEqOneLePow_3]
  have h1 : hi * a * realInProof_3 ≤ a * (β * T ^ 2) * realInProof_3 := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsTImpl hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hPowEqLeTrans_35 : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have k1Impl : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have k2Impl : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [k2Impl, hNormLeT, mul_one] at k1Impl
    have k3 : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

end ArtinLSeries.ResidueInvariance.ZpowOneAddZpowPosTheory
