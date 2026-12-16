module
public import P.ResidueBoxProfiles.RampProfileBounds.SubalgebraEqTop
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.GaloisConjugateShifts

theorem toNNRealIdentity_18 {h η β : ℝ} {r : ℕ} {Φ : Type} (hr : 1 ≤ r) (finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof)
    (α : Φ × Fin (r + 1)) :
    (Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) * (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) •
        ShiftedCoefficientFamilies.mulVecInProof (2 * r : ℝ≥0) (SqrtMulEnvTheory.subalgebraEqTop h η β r finiteIndexInProof_18) α =
      Real.toNNReal (artinLSeriesCutOutInWeight_3 h) • artinLSeries_2 (artinLSeriesCutOutInWeight β r) ((finiteIndexInProof_18 α).of_applyInProof h η) (MatrixInProof.of_applyInProof (fun j k => (r : ℝ≥0) * finiteIndexInProof_18 α j k) h η) := by
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) ≠ 0 := by
    have : 1 ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
    exact_mod_cast (show artinLSeriesCutOutInWeight_2 β r ≠ 0 by omega)
  have hc : Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) * (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ = Real.toNNReal (artinLSeriesCutOutInWeight_3 h) := by
    rw [mul_comm (artinLSeriesCutOutInWeight_3 h), Real.toNNReal_mul (by positivity), Real.toNNReal_natCast, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ hρ, one_mul]
  rw [hc]
  congr 1
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((artinLSeriesCutOutInWeight β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  have hle : (l : ℕ) ≤ artinLSeriesCutOutInWeight β r := Nat.lt_succ_iff.mp l.isLt
  simp only [ShiftedCoefficientFamilies.mulVecInProof, SqrtMulEnvTheory.subalgebraEqTop, SqrtMulEnvTheory.artinLSeriesCutOutInWeight_7, MatrixInProof.of_applyInProof, GaloisConjugateShifts.artinLSeries_2, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [show ((artinLSeriesCutOutInWeight β r - (l : ℕ) + r : ℕ) : ℝ≥0) = ((artinLSeriesCutOutInWeight β r - (l : ℕ) : ℕ) : ℝ≥0) + r by push_cast; ring]
    field_simp
  · simp

end ArtinLSeries.CutOutInWeightImpl.HPosMeasureTheoryTheory
