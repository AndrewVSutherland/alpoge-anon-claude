module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.OrderLinearOrderCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem submonoidEndLeMatrix_2 (s w : OnePoint K) (z : M.F) {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) :
    submonoidEnd.isIntegralToSubring s z ξ - ξ.ringHomEqSupport ≤ conePairing (ξ.ringHomBound w) z := by
  obtain ⟨b, hb⟩ : ∃ b : OnePoint K, b ≠ s := exists_ne s
  have h := addLeMatrix p hb.symm z 0 hξ
  rw [submonoidEnd.valueEqZero_29, RadialMetricAction.boxEqTop] at h
  have h2 := submonoidEnd.matrixBound_5 ξ (submonoidEnd.coeffEqSupport _ z) w
  rw [submonoidEnd.zIdentity_3] at h2
  linarith

end ZeroFreeHalfPlane.Field.OrderLinearOrderCondition
