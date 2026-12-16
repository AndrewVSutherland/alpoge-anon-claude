module
public import P.ResidueBoxFamilies.ProductApproximation.Base

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory.Base

variable {T h Y carrierInProof_13 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y carrierInProof_13 Θ η s c K n)
include b

theorem logLeMul_19 {C₂ rr : ℝ} (hC₂ : |C₂| ≤ K) (hrrImpl : rr ≤ carrierInProof_13) : C₂ * Real.log T + 2 * rr ≤ 3 * Θ := by
  have hL := b.oneLeLog_17
  have h1 : C₂ * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans hC₂) (by linarith)
  have h2 := b.logLeN_2
  have h3 := b.addBound_6
  have h4 := b.hLe_14
  linarith

theorem sqrtBound_50 {C₂ intermediateFieldIndepConditionMap e7Impl r rr o : ℝ} (hC₂ : |C₂| ≤ K) (h9Impl : Θ ^ 100 * intermediateFieldIndepConditionMap ≤ η) (hValueNonneg_56 : e7Impl ≤ intermediateFieldIndepConditionMap) (hValueNonneg_146 : 0 ≤ e7Impl)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (hRrNonneg : 0 ≤ rr) (hrrImpl : rr ≤ carrierInProof_13) (hONonneg_2 : 0 ≤ o) (hOLePow : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₂ * e7Impl + C₂ * η * Real.sqrt (r * carrierInProof_13) + C₂ * Real.sqrt (rr + 1) * o + C₂ * T⁻¹ ≤ Real.sqrt η := by
  have hCK : C₂ ≤ K := (le_abs_self C₂).trans hC₂
  have hK1 := b.hOneLeK
  have cardInProof_129 := b.hLe_20
  have hEInProof_7 := b.hLe_14
  have hη := b.hValuePos_2
  have hT := b.tPosInProof
  have t1 : C₂ * e7Impl ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK hValueNonneg_146).trans (b.mulLeSqrt h9Impl hValueNonneg_56 hValueNonneg_146)
  have hsq1 : Real.sqrt (r * carrierInProof_13) ≤ carrierInProof_13 := by
    rw [Real.sqrt_le_left (by linarith)]
    have : r ≤ carrierInProof_13 := hr.trans b.addBound_6
    nlinarith
  have t2 : C₂ * η * Real.sqrt (r * carrierInProof_13) ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (r * carrierInProof_13) := Real.sqrt_nonneg _
    calc C₂ * η * Real.sqrt (r * carrierInProof_13) ≤ K * η * Real.sqrt (r * carrierInProof_13) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hη.le) hs0
      _ ≤ K * η * carrierInProof_13 := mul_le_mul_of_nonneg_left hsq1 (by positivity)
      _ ≤ Real.sqrt η / 100 := b.mulLeSqrt_2
  have hPowEqPolynomial : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have hsq2 : Real.sqrt (rr + 1) ≤ Θ := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have t3Impl : C₂ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    calc C₂ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * o :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hs0) hONonneg_2
      _ ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hOLePow (by positivity)
      _ ≤ Real.sqrt η / 100 := b.powLeSqrt_2 hx
  have univPiFinset : C₂ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have hx : K ≤ K * Θ ^ 2 := by
      have : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    calc C₂ * T⁻¹ ≤ K * T⁻¹ := mul_le_mul_of_nonneg_right hCK (inv_nonneg.mpr hT.le)
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left b.powBoundInProof_313 (by linarith)
      _ ≤ Real.sqrt η / 100 := b.powLeSqrt_2 hx
  have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  linarith

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BaseSqrtLeLeftTheory.Base
