module

public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear
public import P.ResidueConePoints.GaloisConjugateShifts.Slice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinLSeries.GaloisConjugateShifts.SliceRevTheory.MeasurableCeilMinLeMinLeftTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.GaloisConjugateShifts

theorem measurableMatrix (P : MatrixInProof) (h η : ℝ) (j : ℕ) : Measurable (MatrixInProof.of_applyInProof P h η j) := by
  unfold MatrixInProof.of_applyInProof
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

theorem matrixLeOne_9 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η j μ ≤ 1 := by
  unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
  split_ifs <;> simp

theorem matrixBound_267 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η (j + 1) μ ≤ MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η j μ := by
  unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
  split_ifs <;> first | omega | simp

theorem matrixEqZero_144 (g : ℤ → ℕ) (h η : ℝ) {j : ℕ} (hj : ∀ t, g t ≤ j) (μ : ℝ) :
    MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η j μ = 0 := by
  unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
  split_ifs with h1 h2
  · exact absurd h2 (not_lt.2 (hj _))
  · rfl
  · rfl

theorem matrixOfApply_6 {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    matrixOfApply_2 (n := n) f h η t j μ = ∑ k' : Fin n, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f t k - k') h η j μ := by
  simp [matrixOfApply_2, Finset.sum_apply]

theorem unfoldSumApply {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    matrixOfApply_2 (n := n) f h η t j μ ≤ n := by
  rw [matrixOfApply_6]
  calc ∑ k' : Fin n, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f t k - k') h η j μ
      ≤ ∑ cardCardUniv : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun _ _ => matrixLeOne_9 _ _ _ _ _
    _ = n := by simp

theorem mulPos_17 {N n M k : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (β : Fin N × Fin n × Fin M) (hIcoInclusion : ArtinLSeriesCondition_3 β₀ η k (f β.1)) (hβ₀ : β₀ ≤ 1 / 100) (j : ℕ) (μ : ℝ)
    (hNeInProof : matrixOfApply f h η β j μ ≠ 0) : 0 < μ ∧ μ ≤ 3 * h := by
  unfold matrixOfApply MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42 at hNeInProof
  split_ifs at hNeInProof with hμ hj
  · refine ⟨hμ, ?_⟩
    have hft : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
      dsimp only at hj
      omega
    have h1 := (hIcoInclusion.2 _ hft).2
    have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
      have := Int.le_ceil (Real.log (μ / h) / η)
      push_cast
      linarith
    have h3 : Real.log (μ / h) ≤ 1 / 100 := by
      rw [div_le_iff₀ hη] at h2
      linarith
    have h4 := Real.one_sub_inv_le_log_of_pos (div_pos hμ hh)
    rw [inv_div] at h4
    have h6Impl : 99 / 100 ≤ h / μ := by linarith
    rw [le_div_iff₀ hμ] at h6Impl
    linarith
  · simp at hNeInProof
  · simp at hNeInProof

theorem artinLSeriesBound (r : ℕ) (i : Fin (r + 1)) {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) (formHeightInProof_9 : μ ≤ 3 * h) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ArtinLSeries.ProjectiveLineCones.matrixZMod r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have hi0Impl : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hc1 : 2 * μ / (3 * h) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc0 : 0 ≤ 2 * μ / (3 * h) := by positivity
  unfold ArtinLSeries.ProjectiveLineCones.matrixZMod
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hc0) (sub_nonneg.2 hi0Impl),
    mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hi)]

theorem measurableCondition_49 {ω : TotalDegreeRegularCondition} {n k N M r : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hW : ZeroFreeHalfPlane.IooCondition)
    (hw : AddMonoidAlgebraCondition ω n k f β₀ h η) (hk : 1 ≤ k) (hr : r = 50 * k) {P : Nat.Primes} (hP : P ∈ ω.S)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) :
    MeasurableCondition n (artinLSeries_7 (n := k) f h η r h β i) ∧ ∀ m μ, (artinLSeries_7 (n := k) f h η r h β i m μ : ℝ) ≤ 51 * k := by
  obtain ⟨hh, hη, -, hknImpl, hIcoInclusion, hβ₀, -, -⟩ := hw
  have hb1 : ∀ j μ, matrixOfApply f h η β j μ ≤ 1 := fun j μ => matrixLeOne_9 _ _ _ _ _
  have hbound : ∀ m μ, artinLSeries_7 (n := k) f h η r h β i m μ ≤ ((51 * k : ℕ) : ℝ≥0) := by
    intro m μ
    unfold artinLSeries_7 matrixZModToNNReal
    have hc := unfoldSumApply (n := k) f h η β.1 m μ
    have hcb : ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ArtinLSeries.ProjectiveLineCones.matrixZMod r i).toNNReal * matrixOfApply f h η β m μ ≤
        (r : ℝ≥0) := by
      by_cases hz : matrixOfApply f h η β m μ = 0
      · simp [hz]
      · obtain ⟨hμ, formHeightInProof_9⟩ := mulPos_17 hh hη β (hIcoInclusion β.1) hβ₀ m μ hz
        calc _ ≤ (r : ℝ≥0) * 1 := mul_le_mul' (artinLSeriesBound r i hh hμ formHeightInProof_9) (hb1 m μ)
          _ = r := mul_one _
    calc _ ≤ (k : ℝ≥0) + (r : ℝ≥0) := add_le_add hc hcb
      _ = ((51 * k : ℕ) : ℝ≥0) := by rw [hr]; push_cast; ring
  refine ⟨⟨fun m => ?_, ⟨_, hbound⟩, fun m μ => ?_, fun m hm => ?_⟩, fun m μ => ?_⟩
  · unfold artinLSeries_7 matrixZModToNNReal
    have hcmImpl : Measurable (matrixOfApply_2 (n := k) f h η β.1 m) := by
      have : matrixOfApply_2 (n := k) f h η β.1 m =
          fun μ => ∑ k' : Fin k, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun t => f β.1 t - k') h η m μ := by
        funext μ
        exact matrixOfApply_6 _ _ _ _ _ _
      rw [this]
      exact Finset.measurable_sum _ fun _ _ => measurableMatrix _ _ _ _
    have hbmImpl : Measurable (matrixOfApply f h η β m) := measurableMatrix _ _ _ _
    have hcoImpl : Measurable fun μ : ℝ =>
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ArtinLSeries.ProjectiveLineCones.matrixZMod r i).toNNReal :=
      (measurable_const.add ((measurable_const.sub
        ((measurable_const.mul measurable_id).div_const _)).mul_const _)).real_toNNReal
    exact hcmImpl.add (hcoImpl.mul hbmImpl)
  · unfold artinLSeries_7 matrixZModToNNReal
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (matrixBound_267 _ _ _ _ _) (zero_le))
    rw [matrixOfApply_6, matrixOfApply_6]
    exact Finset.sum_le_sum fun _ _ => matrixBound_267 _ _ _ _ _
  · funext μ
    unfold artinLSeries_7 matrixZModToNNReal
    have hz : ∀ c : ℕ, ∀ t, f β.1 t - c ≤ m := fun c t =>
      le_trans (Nat.sub_le _ _) (le_trans ((hIcoInclusion β.1).1 t) (le_trans hknImpl hm))
    have hb0Impl : matrixOfApply f h η β m μ = 0 := matrixEqZero_144 _ _ _ (hz _) _
    have hc0 : matrixOfApply_2 (n := k) f h η β.1 m μ = 0 := by
      rw [matrixOfApply_6]
      exact Finset.sum_eq_zero fun c _ => matrixEqZero_144 _ _ _ (hz c) _
    simp [hb0Impl, hc0]
  · have := hbound m μ
    have h' : (artinLSeries_7 (n := k) f h η r h β i m μ : ℝ) ≤ ((51 * k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'

theorem measurableConditionLeOne_6 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (D : ℕ) {Θ : ℝ} (hΘ : 0 < Θ) (α : ℕ) :
    MeasurableCondition n (slice D Θ a α) ∧ ∀ m μ, slice D Θ a α m μ ≤ 1 := by
  obtain ⟨hm, -, hanti, hzeroImpl⟩ := ha
  have hle : ∀ m μ, slice D Θ a α m μ ≤ 1 := fun m μ => min_le_left _ _
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm' => ?_⟩, hle⟩
  · unfold slice
    exact measurable_const.min
      (((measurable_const.mul (hm m).coe_nnreal_real).div_const Θ).sub_const _).real_toNNReal
  · unfold slice
    refine min_le_min_left _ (Real.toNNReal_le_toNNReal ?_)
    have h1 : (a (m + 1) μ : ℝ) ≤ a m μ := by exact_mod_cast hanti m μ
    have h2 : (D : ℝ) * a (m + 1) μ ≤ D * a m μ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h3 := div_le_div_of_nonneg_right h2 hΘ.le
    linarith
  · funext μ
    simp [slice, hzeroImpl m hm']

end ArtinLSeries.GaloisConjugateShifts.SliceRevTheory.MeasurableCeilMinLeMinLeftTheory
