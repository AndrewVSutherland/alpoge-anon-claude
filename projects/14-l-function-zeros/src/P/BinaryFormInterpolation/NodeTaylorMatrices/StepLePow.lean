module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeSub
public import P.LocalDegreesAtPrimes.WordMatrices.FullWord

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.TaylorMatrix.MeasurableSetIioIntegralIndicatorTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms RadialMetricAction

theorem stepLePow_2 {A : ArithmeticGaussianGeometry} {z : A.M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) :
    FiniteMassSubmoduleSystem.rank (z.step 1) + 1 - FiniteMassSubmoduleSystem.rank (z.step 0) ≤ radius z ^ 2 := by
  classical
  obtain ⟨hc, -, -⟩ := hz
  have hvalImpl : ∀ S : A.M.Sub Unit, ArithmeticProofFramework.val S = FiniteMassSubmoduleSystem.rank S := fun S => FiniteMassSubmoduleSystem.subCardEq S
  have hENNRealGt : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := by
    rw [ArithmeticProofFramework.totalRank, hvalImpl, WordFromColsTheory.subEqCard A Unit]
    simp
  have h1 : FiniteMassSubmoduleSystem.rank (z.step 1) = z.rankMeasure.real (Set.Ici 1) := by
    rw [L2Filtration.rankMeasure_Ici_eq_val_step, hvalImpl]
  have h0 : ∀ ε : ℝ, 0 < ε → ε < 1 → 1 - FiniteMassSubmoduleSystem.rank (z.step 0) = z.rankMeasure.real (Set.Iio (-1 + ε)) := by
    intro ε hε hε'
    have hce : ⌈(-1 + ε : ℝ)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [L2Filtration.realEqStep_2, hENNRealGt, hc (-1 + ε), hce, Int.cast_zero, hvalImpl]
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.rankMeasure := (L2Filtration.memLpInProof z).integrable_sq
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      z.rankMeasure.real (Set.Ici 1) + (1 - ε) ^ 2 * z.rankMeasure.real (Set.Iio (-1 + ε)) ≤ radius z ^ 2 := by
    intro ε hε hε'
    rw [L2Filtration.powEqIntegral]
    have hI1 : MeasureTheory.Integrable ((Set.Ici (1 : ℝ)).indicator (1 : ℝ → ℝ)) z.rankMeasure :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (-1 + ε)).indicator (1 : ℝ → ℝ)) z.rankMeasure :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [← MeasureTheory.integral_indicator_one measurableSet_Ici,
      ← MeasureTheory.integral_indicator_one measurableSet_Iio, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add hI1 (hI2.const_mul _)]
    refine MeasureTheory.integral_mono (hI1.add (hI2.const_mul _)) hsq fun a => ?_
    simp only [Set.indicator, Pi.one_apply, Set.mem_Ici, Set.mem_Iio]
    split_ifs with ha hb hb
    · linarith
    · nlinarith
    · nlinarith
    · nlinarith [sq_nonneg a]
  have hB : 0 ≤ 1 - FiniteMassSubmoduleSystem.rank (z.step 0) := by
    rw [h0 (1 / 2) (by norm_num) (by norm_num)]
    exact MeasureTheory.measureReal_nonneg
  rw [h1]
  set B := 1 - FiniteMassSubmoduleSystem.rank (z.step 0) with hBdefImpl
  by_contra hlt
  push Not at hlt
  set δ := z.rankMeasure.real (Set.Ici 1) + B - radius z ^ 2 with hδ
  have hValueNonneg : 0 < δ := by
    rw [hδ]
    linarith
  set ε := min (1 / 2 : ℝ) (δ / (4 * (B + 1))) with univErase_21
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hValueNonneg (by linarith))
  have hSubMemPow : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hMulBound_44 : ε * (B + 1) ≤ δ / 4 := by
    have := min_le_right (1 / 2 : ℝ) (δ / (4 * (B + 1)))
    rw [← univErase_21] at this
    calc ε * (B + 1) ≤ δ / (4 * (B + 1)) * (B + 1) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = δ / 4 := by field_simp
  have hk := key ε hε0 hSubMemPow
  rw [← h0 ε hε0 hSubMemPow] at hk
  have hPowEqMulNonneg_7 : (1 - 2 * ε) * B ≤ (1 - ε) ^ 2 * B := by nlinarith [mul_nonneg (sq_nonneg ε) hB]
  nlinarith

end ArtinLSeries.NodeInterpolation.TaylorMatrix.MeasurableSetIioIntegralIndicatorTheory
