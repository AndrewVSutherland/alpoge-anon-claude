module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.OverSpecEqAct

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem overSpecEqTop (σ : L ≃ₐ[ℚ] L) : h.overSpec σ Unit ⊤ = ⊤ := by
  refine le_antisymm le_top ?_
  calc (⊤ : h.W.M.Sub Unit) = h.overSpec (σ * σ⁻¹) Unit ⊤ := by rw [mul_inv_cancel, h.overSpecEqS]
    _ = h.overSpec σ Unit (h.overSpec σ⁻¹ Unit ⊤) := h.overSpecIdentity_3 _ _ _
    _ ≤ h.overSpec σ Unit ⊤ := h.overSpecBound σ le_top

def isAlgebraicInProof_6 (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : h.W.M.F :=
  L2Filtration.mapRankPreserving ⟨h.overSpec σ Unit, fun _ _ hS => h.overSpecBound σ hS⟩ (fun S => h.overSpecIdentity σ S) (h.overSpecEqTop σ) y

theorem isAlgebraicEqOverSpec (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) (a : ℝ) : (h.isAlgebraicInProof_6 σ y).step a = h.overSpec σ Unit (y.step a) :=
  L2Filtration.stepIdentity_2 _ _ _ y a

theorem distIdentity_74 (σ : L ≃ₐ[ℚ] L) (y z : h.W.M.F) : dist (h.isAlgebraicInProof_6 σ y) (h.isAlgebraicInProof_6 σ z) = dist y z :=
  (L2Filtration.isometryInProof_4 (L := h.W.M.Sub Unit) ⟨h.overSpec σ Unit, fun _ _ hS => h.overSpecBound σ hS⟩
    (fun S => h.overSpecIdentity σ S) (h.overSpecEqTop σ) (fun a b => h.overSpecIdentity_2 σ a b)).dist_eq y z

theorem isAlgebraicIdentity_3 (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : (h.isAlgebraicInProof_6 σ y).firstMoment = y.firstMoment ∧ h.isAlgebraicInProof_6 σ 0 = 0 := by
  refine ⟨?_, L2Filtration.valueEqZero_47 _ _ _⟩
  have hip := L2Filtration.matrixIdentity_92 (L := h.W.M.Sub Unit) ⟨h.overSpec σ Unit, fun _ _ hS => h.overSpecBound σ hS⟩
    (fun S => h.overSpecIdentity σ S) (h.overSpecEqTop σ) (fun a b => h.overSpecIdentity_2 σ a b) (L2Filtration.ofLatticeElement ⊤) y
  rw [L2Filtration.stepIdentityApplyIteEq] at hip
  have ht : ((⟨h.overSpec σ Unit, fun _ _ hS => h.overSpecBound σ hS⟩ : h.W.M.Sub Unit →o h.W.M.Sub Unit) ⊤) = ⊤ :=
    h.overSpecEqTop σ
  rw [ht] at hip
  rw [← L2Filtration.topIdentity_3, ← L2Filtration.topIdentity_3]
  exact hip

theorem isAlgebraicIdentity_2 (σ τ : L ≃ₐ[ℚ] L) (y : h.W.M.F) :
    h.isAlgebraicInProof_6 (σ * τ) y = h.isAlgebraicInProof_6 σ (h.isAlgebraicInProof_6 τ y) ∧ h.isAlgebraicInProof_6 1 y = y := by
  refine ⟨L2Filtration.ext ?_, L2Filtration.ext ?_⟩ <;> funext a
  · rw [h.isAlgebraicEqOverSpec, h.isAlgebraicEqOverSpec, h.isAlgebraicEqOverSpec, h.overSpecIdentity_3]
  · rw [h.isAlgebraicEqOverSpec, h.overSpecEqS]

theorem isAlgebraicIdentity_4 (σ : L ≃ₐ[ℚ] L) (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) : h.isAlgebraicInProof_6 σ (g • y) = g • h.isAlgebraicInProof_6 σ y := by
  refine L2Filtration.ext ?_
  funext a
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix, h.isAlgebraicEqOverSpec, GaussianGeometry.stepEqAct, GaussianGeometry.stepEqAct,
    h.isAlgebraicEqOverSpec, h.overSpecEqAct]

end Ext

end ZeroFreeHalfPlane.Field
