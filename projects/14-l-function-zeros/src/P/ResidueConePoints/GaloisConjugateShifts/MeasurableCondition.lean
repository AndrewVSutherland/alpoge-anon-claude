module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.GaloisConjugateShifts

theorem measurableCondition_11 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa only [Pi.smul_apply] using (hm m).const_smul t
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · funext μ
    simp [hz m hm']

theorem measurableCondition_15 {n r : ℕ} {b c : ℕ → ℝ → ℝ≥0} (hb : MeasurableCondition n b) (hc : MeasurableCondition n c) (i : Fin (r + 1)) :
    MeasurableCondition n (artinLSeries_2 r b c i) := by
  obtain ⟨hbmImpl, ⟨B, hB⟩, hbdImpl, hbz⟩ := hb
  obtain ⟨hcmImpl, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + C, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ
    exact (measurable_const.mul (hbmImpl m)).add (hcmImpl m)
  · simp only [artinLSeries_2]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hC m μ)
  · simp only [artinLSeries_2]
    exact add_le_add (mul_le_mul_of_nonneg_left (hbdImpl m μ) (by positivity)) (hcd m μ)
  · funext μ
    simp [artinLSeries_2, hbz m hm, hcz m hm]

theorem artinLSeriesBound_4 {r : ℕ} {a μ : ℝ} (ha : 0 < a) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 2 * a) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ArtinLSeries.ProjectiveLineCones.matrixZMod r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  push_cast
  have ht0Impl : 0 ≤ 2 * μ / (3 * a) := by positivity
  have ht1Impl : 2 * μ / (3 * a) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hi0Impl : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hir : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  simp only [ArtinLSeries.ProjectiveLineCones.matrixZMod]
  nlinarith [mul_nonneg ht0Impl (sub_nonneg.2 hir), mul_nonneg (sub_nonneg.2 ht1Impl) hi0Impl]

theorem measurableCondition_36 {n r : ℕ} {a : ℝ} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : MeasurableCondition n b)
    (hc : MeasurableCondition n c) (hbs : ∀ j μ, b j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * a) (i : Fin (r + 1)) :
    MeasurableCondition n (matrixZModToNNReal r a b c i) := by
  obtain ⟨hbmImpl, ⟨B, hB⟩, hbdImpl, hbz⟩ := hb
  obtain ⟨hcmImpl, ⟨C, hC⟩, hcd, hcz⟩ := hc
  have hcoImpl : ∀ j μ, ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ArtinLSeries.ProjectiveLineCones.matrixZMod r i).toNNReal * b j μ ≤
      (r : ℝ≥0) * B := by
    intro j μ
    by_cases h0 : b j μ = 0
    · simp [h0]
    obtain ⟨hμ0, hμ1⟩ := hbs j μ h0
    exact mul_le_mul' (artinLSeriesBound_4 ha hμ0 hμ1 i) (hB j μ)
  refine ⟨fun m => ?_, ⟨C + (r : ℝ≥0) * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ArtinLSeries.ProjectiveLineCones.matrixZMod r i).toNNReal * b m μ
    exact (hcmImpl m).add ((Measurable.real_toNNReal (by fun_prop)).mul (hbmImpl m))
  · simp only [matrixZModToNNReal]
    exact add_le_add (hC m μ) (hcoImpl m μ)
  · simp only [matrixZModToNNReal]
    exact add_le_add (hcd m μ) (mul_le_mul_of_nonneg_left (hbdImpl m μ) (by positivity))
  · funext μ
    simp [matrixZModToNNReal, hbz m hm, hcz m hm]

end ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory
