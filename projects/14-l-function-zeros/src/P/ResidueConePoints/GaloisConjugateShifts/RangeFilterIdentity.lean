module

public import P.ResidueConePoints.GaloisConjugateShifts.Slice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem matrixIdentity_887 (P : MatrixInProof) {h : ℝ} (hh : 0 < h) (η : ℝ) (j : ℕ) (μ : ℝ) :
    MatrixInProof.of_applyInProof P h η j μ = MatrixInProof.of_applyInProof P 1 η j (μ / h) := by
  unfold MatrixInProof.of_applyInProof
  rw [div_one]
  by_cases hμ : 0 < μ
  · simp only [hμ, div_pos hμ hh, ↓reduceIte]
  · have hμ' : ¬ 0 < μ / h := fun h' => hμ (by
      have := mul_pos h' hh
      rwa [div_mul_cancel₀ _ hh.ne'] at this)
    simp only [hμ, hμ', ↓reduceIte]

theorem fieldSimpSumApply {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h : ℝ} (hh : 0 < h) (η : ℝ) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    artinLSeries_7 (n := k) f h η r h β i j μ = artinLSeries_7 (n := k) f 1 η r 1 β i j (μ / h) := by
  have e : 2 * (μ / h) / (3 * 1) = 2 * μ / (3 * h) := by
    field_simp
  simp only [artinLSeries_7, matrixZModToNNReal, matrixOfApply, matrixOfApply_2, Finset.sum_apply, matrixIdentity_887 _ hh, e]

theorem rangeFilterIdentity_4 (t : ℕ → ℝ → ℝ≥0) {h : ℝ} (hh : 0 < h) (η : ℝ) (m : ℕ) :
    rangeFilter_8 (fun j μ => t j (μ / h)) h η m = rangeFilter_8 t 1 η m := by
  classical
  funext k'
  unfold rangeFilter_8
  congr 1
  apply Finset.filter_congr
  intro j _
  constructor
  · intro H ν h1 h2
    have := H (h * ν) (by rw [one_mul] at h1; exact mul_lt_mul_of_pos_left h1 hh)
      (by rw [one_mul] at h2; exact mul_le_mul_of_nonneg_left h2 hh.le)
    dsimp only at this
    rwa [mul_div_cancel_left₀ _ hh.ne'] at this
  · intro H μ h1 h2
    apply H
    · rw [one_mul, lt_div_iff₀ hh, mul_comm]; exact h1
    · rw [one_mul, div_le_iff₀ hh, mul_comm]; exact h2

end ArtinLSeries.GaloisConjugateShifts
