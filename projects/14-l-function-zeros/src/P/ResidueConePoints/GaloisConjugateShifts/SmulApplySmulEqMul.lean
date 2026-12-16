module
public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem unfoldMatrix_9 {ω : TotalDegreeRegularCondition} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : AddMonoidAlgebraCondition ω n k f β₀ h η) {β : Fin N × Fin k × Fin M} {j : ℕ} {μ : ℝ}
    (hb : matrixOfApply (n := k) f h η β j μ ≠ 0) : 2 * μ ≤ 3 * h := by
  obtain ⟨hh, hη, -, -, hIcoInclusion, hβ₀, -, -⟩ := hw
  unfold matrixOfApply MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42 at hb
  by_cases hμ : 0 < μ
  · rw [if_pos hμ] at hb
    by_cases hj : j < f β.1 (⌈Real.log (μ / h) / η⌉ - 1) - (β.2.1 : ℕ)
    · have hf : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by omega
      obtain ⟨-, hK⟩ := (hIcoInclusion β.1).2 _ hf
      have h1 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
        push_cast
        linarith [Int.le_ceil (Real.log (μ / h) / η)]
      have h2 : Real.log (μ / h) ≤ 1 / 100 := by
        have h3 : Real.log (μ / h) ≤ (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η := by
          rwa [div_le_iff₀ hη] at h1
        linarith
      by_contra hc
      push_neg at hc
      have hq : 0 < μ / h := div_pos hμ hh
      have h4 := Real.one_sub_inv_le_log_of_pos hq
      have h5 : (μ / h)⁻¹ < 2 / 3 := by
        rw [inv_div, div_lt_iff₀ hμ]
        linarith
      linarith
    · rw [if_neg hj] at hb
      exact absurd rfl hb
  · rw [if_neg hμ] at hb
    exact absurd rfl hb

theorem smulApplySmulEqMul_3 {ω : TotalDegreeRegularCondition} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : AddMonoidAlgebraCondition ω n k f β₀ h η)
    (c₀ : ℝ≥0) (r : ℕ) (β : Fin N × Fin k × Fin M) (p : ℕ) :
    ProjectiveLineCones.UnivFilterCondition_2 p (c₀ • artinLSeries_7 (n := k) f h η r h β) := by
  intro i j μ _
  simp only [Pi.smul_apply, artinLSeries_7, matrixZModToNNReal, smul_eq_mul]
  by_cases hb : matrixOfApply (n := k) f h η β j μ = 0
  · simp [hb]
  · gcongr
    all_goals first
      | (have hμ := unfoldMatrix_9 hw hb
         have hh : 0 < h := hw.1
         rw [sub_nonneg, div_le_one (by positivity)]
         exact hμ)
      | (have hs : (((i.succ : Fin (r + 1)) : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 := by simp
         simp only [ProjectiveLineCones.matrixZMod, Fin.coe_castSucc]
         linarith)

end ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory
