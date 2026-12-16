module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace ArtinLSeries.ToExtSqrtPosTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem toExtSqrt (w : QuantitativeImpl.PairMemDomUpperData L) {Γ : Type} {Y : MixedSampleSpace → Γ} (hY : Loc Y) {T : ℝ} (hT : 10 ^ 8 ≤ T)
    (hH : ArithmeticProofFramework.ResidueGeometry.H Y ≤ T ^ (1 / 4 : ℝ)) : subringPadicAlgCl w.toExt (Real.sqrt T) (T ^ 3)⁻¹ (entropyFiltration w.W Y) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by norm_num) hT
  let a : ℝ≥0 := ⟨Real.sqrt T, Real.sqrt_nonneg T⟩
  have ha0 : 0 < a := by
    change (0 : ℝ) < Real.sqrt T
    exact Real.sqrt_pos.mpr hT0Impl
  have haTImpl : (a : ℝ) ^ 2 = T := Real.sq_sqrt hT0Impl.le
  refine ⟨(entropyFiltration w.W Y).truncate a, stepCondition_2 a _, ?_⟩
  have hd := IntegrableDoubleFactorialCondition.distIdentity_15 (submoduleSizeSubmoduleCondition (W := w.W) hY) (le_refl (radius (entropyFiltration w.W Y))) ha0 (k := 20) (by norm_num)
  have hn : radius (entropyFiltration w.W Y) ^ 2 = ArithmeticProofFramework.ResidueGeometry.H Y := radius_sq_entropyFiltration_eq_entropy hY
  rw [haTImpl, hn] at hd
  set u := T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hT0Impl _
  have hPowIdentity_10 : u ^ 4 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hOneDivIdentity_2 : (100 : ℝ) ≤ u := by
    have h4 : (100 : ℝ) ^ 4 ≤ u ^ 4 := by rw [hPowIdentity_10]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hu0.le (by norm_num)).mp h4
  set v := u⁻¹ with hvImpl
  have hv0Impl : 0 < v := inv_pos.mpr hu0
  have huv : u * v = 1 := mul_inv_cancel₀ hu0.ne'
  have hByIdentity_735 : v ≤ 1 / 100 := by
    rw [hvImpl, one_div]
    exact inv_anti₀ (by norm_num) hOneDivIdentity_2
  have hH0 : 0 ≤ ArithmeticProofFramework.ResidueGeometry.H Y := by rw [← hn]; positivity
  set q := 2 * ((20 : ℕ) : ℝ) * ArithmeticProofFramework.ResidueGeometry.H Y / T with hq
  have hq0Impl : 0 ≤ q := by rw [hq]; positivity
  have hqv : q ≤ 40 * v ^ 3 := by
    rw [hq, ← hPowIdentity_10, div_le_iff₀ (by positivity)]
    have : 40 * v ^ 3 * u ^ 4 = 40 * u * (u * v) ^ 3 := by ring
    rw [this, huv]
    push_cast
    nlinarith
  have hInlDistinct_2 : q ^ 20 ≤ (40 * v ^ 3) ^ 20 := pow_le_pow_left₀ hq0Impl hqv 20
  have hsq : dist (entropyFiltration w.W Y) ((entropyFiltration w.W Y).truncate a) ^ 2 ≤ ((T ^ 3)⁻¹) ^ 2 := by
    have hTvImpl : (T ^ 3)⁻¹ = v ^ 12 := by
      rw [← hPowIdentity_10, hvImpl]
      ring
    have hmainImpl : T * q ^ 20 ≤ v ^ 24 := by
      calc T * q ^ 20 ≤ u ^ 4 * (40 * v ^ 3) ^ 20 := by
              rw [← hPowIdentity_10]; exact mul_le_mul_of_nonneg_left hInlDistinct_2 (by positivity)
        _ = (u * v) ^ 4 * (40 ^ 20 * v ^ 32) * v ^ 24 := by ring
        _ ≤ 1 * 1 * v ^ 24 := by
              rw [huv, one_pow]
              gcongr
              calc (40 : ℝ) ^ 20 * v ^ 32 ≤ 40 ^ 20 * (1 / 100) ^ 32 := by gcongr
                _ ≤ 1 := by norm_num
        _ = v ^ 24 := by ring
    rw [hTvImpl]
    calc dist (entropyFiltration w.W Y) ((entropyFiltration w.W Y).truncate a) ^ 2 ≤ T * q ^ 20 := hd
      _ ≤ v ^ 24 := hmainImpl
      _ = (v ^ 12) ^ 2 := by ring
  have hpos : 0 ≤ (T ^ 3)⁻¹ := by positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hpos (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

end ArtinLSeries.ToExtSqrtPosTheory

end
