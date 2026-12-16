import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionCondition
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private lemma mulIdentity_865 {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (M : matrixSymplecticGroup g ℝ) (N : matrixSymplecticGroup g ℚ) :
    (M * N.map (Rat.cast : ℚ → ℝ)).map l = M.map l * N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma mulIdentity_1078 {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (N : matrixSymplecticGroup g ℚ) (M : matrixSymplecticGroup g ℝ) :
    (N.map (Rat.cast : ℚ → ℝ) * M).map l = N * M.map l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

private lemma castInProof_53 {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (N : matrixSymplecticGroup g ℚ) :
    (r • N.map (Rat.cast : ℚ → ℝ)).map l = l r • N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma castMatrixCast {g : ℕ} (γ : submoduleAddSubmonoid g) :
    castMatrix ℝ γ = (castMatrix ℚ γ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp [castMatrix]

private lemma castInProof_93 {g : ℕ} (γ : submoduleAddSubmonoid g) (b : matrixSymplecticGroup g ℚ) :
    castMatrixMatrix ℝ γ (b.map (Rat.cast : ℚ → ℝ)) = (castMatrixMatrix ℚ γ b).map (Rat.cast : ℚ → ℝ) := by
  have h : ∀ X Y : matrixSymplecticGroup g ℚ, (X * Y).map (Rat.cast : ℚ → ℝ) =
      X.map (Rat.cast : ℚ → ℝ) * Y.map (Rat.cast : ℚ → ℝ) :=
    fun X Y => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [castMatrixMatrix, castMatrixMatrix, castMatrixCast, castMatrixCast, h, h]

private lemma castInProof_54 {g : ℕ} (γ : submoduleAddSubmonoid g) (b : matrixSymplecticGroup g ℚ) :
    castMatrixMatrix ℝ γ (b.map (Rat.cast : ℚ → ℝ)) - b.map (Rat.cast : ℚ → ℝ) =
      (castMatrixMatrix ℚ γ b - b).map (Rat.cast : ℚ → ℝ) := by
  rw [castInProof_93]
  ext i j
  simp

private lemma oneIdentity_333 {g : ℕ} (R : Type) [CommRing R] (γ : submoduleAddSubmonoid g) : castMatrixMatrix R γ 1 = 1 := by
  have h : ∀ X Y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (X * Y).map (Int.cast : ℤ → R) = X.map (Int.cast : ℤ → R) * Y.map (Int.cast : ℤ → R) :=
    fun X Y => Matrix.map_mul (f := Int.castRingHom R)
  have hγ : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  rw [castMatrixMatrix, Matrix.mul_one, castMatrix, castMatrix, ← h, hγ]
  ext i j
  simp [Matrix.one_apply]

private lemma matrixCast_16 (g : ℕ) :
    Matrix.J (Fin g) ℝ = (Matrix.J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem submodulePushNeg : IsOpenIsConnectedCondition_4 := by
  intro g Γ a l
  refine ⟨fun ⟨s, c, hs, h⟩ => ⟨s, fun γ => l (c γ), hs, fun b => ?_⟩, fun ha => ?_⟩
  ·
    have hsum : (∑ γ ∈ s, c γ) • (1 : matrixSymplecticGroup g ℝ) = 0 := by
      have h1 := h 1
      simp only [Matrix.mul_one, Matrix.one_mul, sub_self, oneIdentity_333] at h1
      rw [Finset.sum_smul, ← h1]
    have key : ∀ B : matrixSymplecticGroup g ℝ, a * B - B * a = ∑ γ ∈ s, c γ • (castMatrixMatrix ℝ γ B - B) := by
      intro B
      have hB : ∑ γ ∈ s, c γ • B = 0 := by
        rw [← Finset.sum_smul, ← Matrix.mul_one B, ← Matrix.mul_smul, hsum, Matrix.mul_zero]
      simp only [smul_sub, Finset.sum_sub_distrib, hB, sub_zero]
      exact h B
    have hb := congrArg (fun M : matrixSymplecticGroup g ℝ => M.map l) (key (b.map (Rat.cast : ℚ → ℝ)))
    simp only [castInProof_54] at hb
    have hmapImpl : ∀ M N : matrixSymplecticGroup g ℝ, (M - N).map l = M.map l - N.map l := fun M N => by
      ext i j; simp
    have hmapsum : ∀ F : submoduleAddSubmonoid g → matrixSymplecticGroup g ℝ, (∑ γ ∈ s, F γ).map l = ∑ γ ∈ s, (F γ).map l :=
      fun F => by ext i j; simp [Matrix.sum_apply]
    rw [hmapImpl, mulIdentity_865, mulIdentity_1078, hmapsum] at hb
    simp only [castInProof_53] at hb
    have hidImpl : ∀ M : matrixSymplecticGroup g ℚ, M.map (Rat.cast : ℚ → ℚ) = M := fun M => by ext i j; simp
    simpa [hidImpl] using hb
  ·
    unfold MatrixMatrixCondition at ha ⊢
    have h0 := congrArg (fun M : matrixSymplecticGroup g ℝ => M.map l) ha
    rw [matrixCast_16] at h0
    have hmapImpl : ∀ M N : matrixSymplecticGroup g ℝ, (M + N).map l = M.map l + N.map l := fun M N => by
      ext i j; simp
    rw [hmapImpl, mulIdentity_865, mulIdentity_1078, Matrix.transpose_map] at h0
    rw [h0]
    exact Matrix.map_zero _ (map_zero l)

end SiegelModularVarieties.SequenceOfBlowupsCondition
