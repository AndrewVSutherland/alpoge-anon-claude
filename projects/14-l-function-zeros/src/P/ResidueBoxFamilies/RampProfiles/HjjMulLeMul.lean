module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.GaloisShiftParameters.AntitoneIco

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory.HjjMinLeMinTheory

theorem ofApplyEqMin (P : MatrixInProof) (θ : ℝ≥0) (h η : ℝ) :
    (matrixInProof_146 P θ).of_applyInProof h η = fun j μ => min (P.of_applyInProof h η j μ) θ := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_146]
  split_ifs <;> simp

theorem ofApplyIdentity_3 (P : MatrixInProof) (θ : ℝ≥0) (h η : ℝ) :
    (matrixInProof_111 P θ).of_applyInProof h η = fun j μ => P.of_applyInProof h η j μ - θ := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_111]
  split_ifs <;> simp

theorem ofApplyIdentity_5 (c : ℝ≥0) (P : MatrixInProof) (h η : ℝ) : (matrixInProof_299 c P).of_applyInProof h η = c • P.of_applyInProof h η := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_299, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem matrixEqOfApply (P P' : MatrixInProof) (h η : ℝ) :
    (matrixInProof_299 (1 / 2) (P + P')).of_applyInProof h η = (1 / 2 : ℝ≥0) • (P.of_applyInProof h η + P'.of_applyInProof h η) := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_299, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem ofApplyIdentity_7 (P : MatrixInProof) (θ : ℝ≥0) (h η : ℝ) :
    (matrixInProof_299 (1 / 2) (P + matrixInProof_146 P θ)).of_applyInProof h η =
      (1 / 2 : ℝ≥0) • (P.of_applyInProof h η + fun j μ => min (P.of_applyInProof h η j μ) θ) := by
  rw [matrixEqOfApply, ofApplyEqMin]

theorem ofApplyIdentity_6 (P : MatrixInProof) (θ : ℝ≥0) (h η : ℝ) :
    (matrixInProof_299 (1 / 2) (P + matrixInProof_111 P θ)).of_applyInProof h η =
      (1 / 2 : ℝ≥0) • (P.of_applyInProof h η + fun j μ => P.of_applyInProof h η j μ - θ) := by
  rw [matrixEqOfApply, ofApplyIdentity_3]

variable {P P' : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ}

theorem hjjMinLeMin (hP : P.SubringLamCondition m k₀ k₁) (θ : ℝ≥0) : (matrixInProof_146 P θ).SubringLamCondition m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp only [matrixInProof_146]
    exact min_le_min (h1 k hjj') le_rfl
  · exact (min_le_left _ _).trans (h2 j k)
  · simp [matrixInProof_146, h3 j k hj]
  · refine h4 j k fun h0 => hNeInProof ?_
    simp [matrixInProof_146, h0]

theorem hjjTsubLeTsubRight (hP : P.SubringLamCondition m k₀ k₁) (θ : ℝ≥0) : (matrixInProof_111 P θ).SubringLamCondition m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp only [matrixInProof_111]
    exact tsub_le_tsub_right (h1 k hjj') θ
  · exact tsub_le_self.trans (h2 j k)
  · simp [matrixInProof_111, h3 j k hj]
  · refine h4 j k fun h0 => hNeInProof ?_
    simp [matrixInProof_111, h0]

theorem hjjMulLeMul (hP : P.SubringLamCondition m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) : (matrixInProof_299 c P).SubringLamCondition m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp only [matrixInProof_299]
    exact mul_le_mul' le_rfl (h1 k hjj')
  · simp only [matrixInProof_299]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [matrixInProof_299, h3 j k hj]
  · refine h4 j k fun h0 => hNeInProof ?_
    simp [matrixInProof_299, h0]

theorem h1H2 (hP : P.SubringLamCondition m k₀ k₁) (hP' : P'.SubringLamCondition m k₀ k₁) : (matrixInProof_299 (1 / 2) (P + P')).SubringLamCondition m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨h1Impl, h2', h3Impl, h4Impl⟩ := hP'
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp only [matrixInProof_299, Pi.add_apply]
    exact mul_le_mul' le_rfl (add_le_add (h1 k hjj') (h1Impl k hjj'))
  · have a1 := h2 j k
    have a2 := h2' j k
    simp only [matrixInProof_299, Pi.add_apply]
    rw [← NNReal.coe_le_coe] at a1 a2 ⊢
    push_cast at a1 a2 ⊢
    linarith
  · simp [matrixInProof_299, h3 j k hj, h3Impl j k hj]
  · by_cases h0 : P j k = 0
    · refine h4Impl j k fun h0Impl => hNeInProof ?_
      simp [matrixInProof_299, h0, h0Impl]
    · exact h4 j k h0

end ArtinLSeries.RampProfiles.PowLeNamesTheory.HjjMinLeMinTheory
