module
public import P.ResidueBoxFamilies.ProductApproximation.Base

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory.Base

variable {T h Y carrierInProof_13 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y carrierInProof_13 Θ η s c K n)
include b

theorem sqrtBound_42 {C₄ intermediateFieldIndepConditionMap e8 r rr o : ℝ} (hValueNonneg_45 : |C₄| ≤ K) (h9Impl : Θ ^ 100 * intermediateFieldIndepConditionMap ≤ η) (hLe_93 : e8 ≤ intermediateFieldIndepConditionMap) (hValueNonneg_167 : 0 ≤ e8)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (hRrNonneg : 0 ≤ rr) (hrrImpl : rr ≤ carrierInProof_13) (hONonneg_2 : 0 ≤ o) (hOLePow : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₄ * e8 + C₄ * η * Real.sqrt (r * carrierInProof_13) + C₄ * Real.sqrt (rr + 1) * o + C₄ * T⁻¹ +
        C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
          Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤ Real.sqrt η := by
  have hT := b.tPosInProof
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith [b.tEqLeSelfPowLe]
  have hK := b.hOneLeK
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.leTransLe
  have cardInProof_129 := b.hLe_20
  have hEInProof_7 := b.hLe_14
  have hCK : C₄ ≤ K := (le_abs_self C₄).trans hValueNonneg_45
  have hSqrtEqSqrtNonneg_7 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hA0Impl : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have t1 : C₄ * e8 ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK hValueNonneg_167).trans (b.mulLeSqrt h9Impl hLe_93 hValueNonneg_167)
  have hsr : Real.sqrt (r * carrierInProof_13) ≤ carrierInProof_13 := by
    rw [Real.sqrt_le_left (by linarith)]
    have realInProof_61 : r ≤ carrierInProof_13 := hr.trans b.addBound_6
    nlinarith
  have t2 : C₄ * η * Real.sqrt (r * carrierInProof_13) ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * η ≤ K * η := mul_le_mul_of_nonneg_right hCK b.hValuePos_2.le
    have h2 : C₄ * η * Real.sqrt (r * carrierInProof_13) ≤ K * η * carrierInProof_13 :=
      mul_le_mul h1 hsr (Real.sqrt_nonneg _) (mul_nonneg hK0 b.hValuePos_2.le)
    exact h2.trans b.mulLeSqrt_2
  have t3Impl : C₄ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs1 : Real.sqrt (rr + 1) ≤ rr + 1 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h1 : C₄ * Real.sqrt (rr + 1) ≤ K * Real.sqrt (rr + 1) :=
      mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _)
    have h2 : C₄ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul h1 hOLePow hONonneg_2 (mul_nonneg hK0 (Real.sqrt_nonneg _))
    have hr2Impl : rr + 1 ≤ Θ ^ 2 := by nlinarith
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left (hs1.trans hr2Impl) hK0
    exact h2.trans (b.powLeSqrt_2 hx)
  have univPiFinset : C₄ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * T⁻¹ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul hCK b.powBoundInProof_313 (inv_nonneg.2 hT.le) hK0
    have hx : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (one_le_pow₀ (by linarith))
    exact h1.trans (b.powLeSqrt_2 hx)
  have hPowIdentity_421 : (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) = T ^ (-(9 / 4 : ℝ)) := by
    rw [← Real.rpow_mul hT.le]; norm_num
  have singleIdentity : T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (-(2999 / 1000 : ℝ)) := by
    rw [← Real.rpow_add hT]; norm_num
  have p1 : T ^ (-(9 / 4 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have p2 : T ^ (-(2999 / 1000 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have e2 : T ^ (-2 : ℝ) = T ^ (-1 : ℝ) * T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hT]; norm_num
  have hm0 : 0 ≤ T ^ (-1 : ℝ) := Real.rpow_nonneg hT.le _
  have hsq : Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      2 * T ^ (-1 : ℝ) := by
    rw [hPowIdentity_421, singleIdentity]
    calc Real.sqrt (3 * T ^ (-(9 / 4 : ℝ)) + T ^ (-(2999 / 1000 : ℝ)))
        ≤ Real.sqrt ((2 * T ^ (-1 : ℝ)) * (2 * T ^ (-1 : ℝ))) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * T ^ (-1 : ℝ) := Real.sqrt_mul_self (mul_nonneg (by norm_num) hm0)
  have hPowIdentity_678 : T ^ (1 / 100 : ℝ) * (2 * T ^ (-1 : ℝ)) = 2 * T ^ (-(99 / 100 : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hT]; norm_num
  have p3Impl : T ^ (-(99 / 100 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hb : T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      3 * T ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hT.le (1 / 100 : ℝ))
    linarith
  have hb0Impl : 0 ≤ T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) :=
    add_nonneg hA0Impl (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.sqrt_nonneg _))
  have ltOfLeOfNeSubAddCancel : C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤
      Real.sqrt η / 100 := by
    have h1 : C₄ * (rr + 1) ≤ K * (rr + 1) := mul_le_mul_of_nonneg_right hCK (by linarith)
    have h2 := mul_le_mul h1 hb hb0Impl (mul_nonneg hK0 (by linarith))
    have h3 : (rr + 1) * 3 ≤ Θ ^ 2 := by nlinarith
    have hx : K * (rr + 1) * 3 ≤ K * Θ ^ 2 := by
      calc K * (rr + 1) * 3 = K * ((rr + 1) * 3) := by ring
        _ ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left h3 hK0
    calc _ ≤ K * (rr + 1) * (3 * T ^ (-(1 / 2 : ℝ))) := h2
      _ = K * (rr + 1) * 3 * T ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ Real.sqrt η / 100 := b.powLeSqrt_2 hx
  linarith

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory.Base
