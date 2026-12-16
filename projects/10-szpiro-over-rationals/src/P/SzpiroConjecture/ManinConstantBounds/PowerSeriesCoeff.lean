module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition2
public import P.SzpiroConjecture.ManinConstantBounds.PowerSeries

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
open HasSumPeriodicCondition_3 EisensteinSeries ModularForm

theorem powerSeriesCoeff_3 : CorollariesCondition_118 := by
  refine ⟨![fun q => powerSeries_30 3 240 q ^ 3, fun q => powerSeries_30 5 (-504) q ^ 2],
    ![fun n => PowerSeries.coeff n (powerSeries_12 3 240 ^ 3),
      fun n => PowerSeries.coeff n (powerSeries_12 5 (-504) ^ 2)], ?_, ?_, ?_, ?_⟩
  · intro i q hq
    fin_cases i
    · exact hasSumGtPowerSeries (k := 3) (by norm_num) 240 3 hq
    · exact hasSumGtPowerSeries (k := 5) (by norm_num) (-504) 2 hq
  · intro i γ τ
    fin_cases i
    · change powerSeries_30 3 240 _ ^ 3 = _ * powerSeries_30 3 240 _ ^ 3
      rw [periodicIdentity_6, periodicIdentity_6, powIdentity_365 E₄ γ τ]
      ring
    · change powerSeries_30 5 (-504) _ ^ 2 = _ * powerSeries_30 5 (-504) _ ^ 2
      rw [periodicIdentity_7, periodicIdentity_7, powIdentity_365 E₆ γ τ]
      ring
  · intro i Y hY hHahnSeriesIdentity q hq
    fin_cases i
    · refine (normLePow_13 (k := 3) (by norm_num) 240 (m := 3) (by norm_num) hY hHahnSeriesIdentity
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold corollariesInProof_65
      push_cast
      norm_num [Nat.factorial]
    · refine (normLePow_13 (k := 5) (by norm_num) (-504) (m := 2) (by norm_num) hY hHahnSeriesIdentity
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold corollariesInProof_65
      push_cast
      norm_num [Nat.factorial]
  · intro D c hc
    refine sumEqCountable (u0 := fun q => powerSeries_30 3 240 q ^ 3)
      (u1 := fun q => powerSeries_30 5 (-504) q ^ 2) ?_ (fun r => ?_) D c hc
    · refine normEqCountable
        (a := fun n => ((PowerSeries.coeff n (powerSeries_12 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => hasSumGtPowerSeries (k := 5) (by norm_num) (-504) 2 hq
      have h0 := congrFun h 0
      simp [powerSeriesEqOne_3] at h0
    · refine normEqCountable
        (a := fun n => ((PowerSeries.coeff n (powerSeries_12 3 240 ^ 3) : ℤ) : ℂ) -
          r * ((PowerSeries.coeff n (powerSeries_12 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => ?_
      · have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [powerSeriesEqOne_3, powerSeriesEqMul_2, Pi.zero_apply] at h0 h1
        push_cast at h0 h1
        have hr : r = 1 := by linear_combination -h0
        rw [hr] at h1
        norm_num at h1
      · convert (hasSumGtPowerSeries (k := 3) (by norm_num) 240 3 hq).sub
          ((hasSumGtPowerSeries (k := 5) (by norm_num) (-504) 2 hq).mul_left r) using 1
        ext n
        ring

end Corollaries
