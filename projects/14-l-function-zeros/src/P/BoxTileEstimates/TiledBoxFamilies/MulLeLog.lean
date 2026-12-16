module
public import P.BoxTileEstimates.TiledBoxFamilies.BoxZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem mulLeLog_8 {P M CoprimeSupportSupMatrixToEData T h : ℝ} (hJImpl : 2 ≤ CoprimeSupportSupMatrixToEData) (hT : 100 ≤ T) (hP0 : 0 ≤ P) (hPowBound_76 : P ≤ M)
    (hh : h ≤ P * ((1 / CoprimeSupportSupMatrixToEData) * Real.log (1 / (1 / CoprimeSupportSupMatrixToEData)) + 2 * (1 / CoprimeSupportSupMatrixToEData) +
      ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹))) :
    2 * √h ≤ √M * (4 * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + 4 / T) := by
  have hJ0Impl : 0 < CoprimeSupportSupMatrixToEData := by linarith
  have hT0Impl : 0 < T := by linarith
  have hLogIdentity_9 : Real.log 2 ≤ Real.log CoprimeSupportSupMatrixToEData := Real.log_le_log (by norm_num) hJImpl
  have hl2Impl := Real.log_two_gt_d9
  have hx0 : 0 ≤ 10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData := div_nonneg (by linarith) hJ0Impl.le
  have ha : (1 / CoprimeSupportSupMatrixToEData) * Real.log (1 / (1 / CoprimeSupportSupMatrixToEData)) + 2 * (1 / CoprimeSupportSupMatrixToEData) ≤ 10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData := by
    rw [one_div_one_div]
    have e : (1 / CoprimeSupportSupMatrixToEData) * Real.log CoprimeSupportSupMatrixToEData + 2 * (1 / CoprimeSupportSupMatrixToEData) = (Real.log CoprimeSupportSupMatrixToEData + 2) / CoprimeSupportSupMatrixToEData := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hJ0Impl.le
  have hb : (T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹ ≤ (1 / T) ^ 2 := by
    have hLogEqLogNonneg_13 : Real.log (1 / (T ^ 8)⁻¹) = 8 * Real.log T := by
      rw [one_div, inv_inv, Real.log_pow]; norm_num
    have hLogBound_42 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0Impl).trans (by linarith)
    have h5 : (100 : ℝ) ≤ T ^ 5 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    have h6Impl : 100 * T ≤ T ^ 6 := by
      have e6 : T ^ 6 = T * T ^ 5 := by ring
      rw [e6]; nlinarith
    have hs0 : 0 ≤ (T ^ 8)⁻¹ := by positivity
    have hy : (1 / T) ^ 2 = (T ^ 8)⁻¹ * T ^ 6 := by
      have hT' : T ≠ 0 := hT0Impl.ne'
      field_simp
    rw [hLogEqLogNonneg_13, hy]
    have hk : 8 * Real.log T + 2 ≤ T ^ 6 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk hs0]
  set x := √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) with hxdef
  have hxx : x ^ 2 = 10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData := Real.sq_sqrt hx0
  have hValueNonneg_37 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ 1 / T := by positivity
  have hAlgebraMapNeHv : 0 ≤ x ^ 2 + (1 / T) ^ 2 := by positivity
  have hM0Impl : 0 ≤ M := hP0.trans hPowBound_76
  have hab : h ≤ M * (x ^ 2 + (1 / T) ^ 2) := by
    have hsum : (1 / CoprimeSupportSupMatrixToEData) * Real.log (1 / (1 / CoprimeSupportSupMatrixToEData)) + 2 * (1 / CoprimeSupportSupMatrixToEData) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) ≤ x ^ 2 + (1 / T) ^ 2 := by
      rw [hxx]; linarith
    calc h ≤ _ := hh
      _ ≤ P * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_left hsum hP0
      _ ≤ M * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_right hPowBound_76 hAlgebraMapNeHv
  have hsq : √h ≤ √M * (x + 1 / T) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ x + 1 / T), ← Real.sqrt_mul hM0Impl]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg hM0Impl (mul_nonneg hValueNonneg_37 hy0)]
  have hOneLeSM : 0 ≤ √M := Real.sqrt_nonneg _
  have e4 : 4 / T = 4 * (1 / T) := by ring
  rw [e4]
  nlinarith [mul_nonneg hOneLeSM hValueNonneg_37, mul_nonneg hOneLeSM hy0]

end ArtinLSeries.BoxTileEstimates.BoxMeasureTheoryTheory.BoxValLtTheory
