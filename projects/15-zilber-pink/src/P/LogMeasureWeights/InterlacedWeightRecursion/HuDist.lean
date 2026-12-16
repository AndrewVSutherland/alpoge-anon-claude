module
public import P.GaloisPrimeEstimates.DigitExpansions.Submodule
public import P.GaloisReductionEstimates.LiftingModels.SubmoduleSize

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] (I₀ : Finset MixedAlphabetIndex)

def DistSubmoduleSizeCondition (η : ℝ) (u : W.M.F) : Prop := dist u (projFixedByStabilizer (submoduleSize I₀) u) ≤ η

variable {I₀}

theorem submoduleSizeUnfold {u : W.M.F} (hu : IsFixedByStabilizer (submoduleSize I₀) u) : DistSubmoduleSizeCondition I₀ 0 u := by
  have hc := submoduleMatrixIsClosed (X := W.M.F) (submoduleSize I₀)
  unfold DistSubmoduleSizeCondition projFixedByStabilizer
  rw [projEqX (hc.1.projIdentitySmul hc.2) hu, dist_self]

theorem DistSubmoduleSizeCondition.box {η η' : ℝ} {u u' : W.M.F} (hu : DistSubmoduleSizeCondition I₀ η u) (hu' : DistSubmoduleSizeCondition I₀ η' u') :
    DistSubmoduleSizeCondition I₀ (η + η') (u ⊞₂ u') := by
  have hc := submoduleMatrixIsClosed (X := W.M.F) (submoduleSize I₀)
  have hC := hc.1.projIdentitySmul hc.2
  unfold DistSubmoduleSizeCondition at *
  calc dist (u ⊞₂ u') (projFixedByStabilizer (submoduleSize I₀) (u ⊞₂ u'))
      ≤ dist (u ⊞₂ u') (projFixedByStabilizer (submoduleSize I₀) u ⊞₂ projFixedByStabilizer (submoduleSize I₀) u') :=
        distBound_14 hC _ (hc.1.box _ (projMembership hC u) _ (projMembership hC u'))
    _ ≤ dist u (projFixedByStabilizer (submoduleSize I₀) u) + dist u' (projFixedByStabilizer (submoduleSize I₀) u') := RadialMetricAction.distBound _ _ _ _
    _ ≤ η + η' := add_le_add hu hu'

theorem DistSubmoduleSizeCondition.smul {η : ℝ} {u : W.M.F} (hu : DistSubmoduleSizeCondition I₀ η u) (c : ℝ≥0) : DistSubmoduleSizeCondition I₀ (c * η) (c • u) := by
  have hc := submoduleMatrixIsClosed (X := W.M.F) (submoduleSize I₀)
  have hC := hc.1.projIdentitySmul hc.2
  unfold DistSubmoduleSizeCondition at *
  calc dist (c • u) (projFixedByStabilizer (submoduleSize I₀) (c • u)) ≤ dist (c • u) (c • projFixedByStabilizer (submoduleSize I₀) u) :=
        distBound_14 hC _ (hc.1.smul c _ (projMembership hC u))
    _ = c * dist u (projFixedByStabilizer (submoduleSize I₀) u) := RadialMetricAction.distIdentity c _ _
    _ ≤ c * η := mul_le_mul_of_nonneg_left hu c.coe_nonneg

theorem DistSubmoduleSizeCondition.mono {η η' : ℝ} {u : W.M.F} (hu : DistSubmoduleSizeCondition I₀ η u) (h : η ≤ η') : DistSubmoduleSizeCondition I₀ η' u :=
  le_trans hu h

variable {g : mixedRenamingGroup}

theorem submoduleSize_9 (hg : moveVar g (submoduleSize I₀) = submoduleSize I₀) : L2Filtration.IsOpposite (entropyFiltration W (submoduleSize I₀)) (g • negCoordinateFiltration W I₀) := by
  have h := submoduleSize_3 (W := W) I₀
  have e : g • entropyFiltration W (submoduleSize I₀) = entropyFiltration W (submoduleSize I₀) := by rw [locIdentity g (ExportDependsOnTheory.locSubmoduleSize I₀), hg]
  unfold L2Filtration.IsOpposite at *
  rw [← e, ← isometrySmulLipschitzWithEq, h, valueEqZero_4]

theorem submoduleSize_8 (hg : moveVar g (submoduleSize I₀) = submoduleSize I₀) {u : W.M.F} (hu : IsFixedByStabilizer (submoduleSize I₀) u) :
    IdealIndRenameBindData (entropyFiltration W (submoduleSize I₀)) (g • negCoordinateFiltration W I₀) u := by
  have hl : RenamingDisjointCondition I₀ u := hu.renamingZIdentity (ExportDependsOnTheory.dependsOnSubmoduleSize I₀)
  have hp : RadialMetricAction.IdealIndRenameBindData (entropyFiltration W (submoduleSize I₀)) (negCoordinateFiltration W I₀) u := submoduleSize_12 hl
  have hu' : g • u = u := hu g hg
  have h2 : conePairing u (negCoordinateFiltration W I₀) = conePairing (g • u) (g • negCoordinateFiltration W I₀) := (matrixIdentity_11 g _ _).symm
  rw [hu'] at h2
  unfold RadialMetricAction.IdealIndRenameBindData at hp ⊢
  rw [← h2]
  exact hp

theorem smulCommEq (hg : moveVar g (submoduleSize I₀) = submoduleSize I₀) {u : W.M.F} (hu : IsFixedByStabilizer (submoduleSize I₀) u) (θ : ℝ≥0) :
    u ⊞₂ θ • (g • negCoordinateFiltration W I₀) = g • (u ⊞₂ θ • negCoordinateFiltration W I₀) := by
  rw [isometrySmulLipschitzWithEq, hu g hg, smul_comm g θ (negCoordinateFiltration W I₀)]

theorem submoduleSizeIdentity_9 (hg : moveVar g (submoduleSize I₀) = submoduleSize I₀) {u : W.M.F} (hu : IsFixedByStabilizer (submoduleSize I₀) u) (e : ℝ≥0) :
    (u ⊞₂ (1 / 2 : ℝ≥0) • entropyFiltration W (submoduleSize I₀)) ⊞₂ (1 / 2 + e) • (g • negCoordinateFiltration W I₀) = u ⊞₂ e • (g • negCoordinateFiltration W I₀) := by
  have h : entropyFiltration W (submoduleSize I₀) ⊞₂ g • negCoordinateFiltration W I₀ = 0 := submoduleSize_9 hg
  have hpu := submoduleSize_8 hg hu
  have hF : RadialMetricAction.IdealIndRenameBindData (entropyFiltration W (submoduleSize I₀)) (g • negCoordinateFiltration W I₀) (entropyFiltration W (submoduleSize I₀)) := submoduleSize_8 hg (submoduleMatrix_3 (ExportDependsOnTheory.locSubmoduleSize I₀))
  have hx : RadialMetricAction.IdealIndRenameBindData (entropyFiltration W (submoduleSize I₀)) (g • negCoordinateFiltration W I₀) (u ⊞₂ (1 / 2 : ℝ≥0) • entropyFiltration W (submoduleSize I₀)) :=
    IdealIndRenameBindData.box h hpu (hF.smul _)
  have h1 := (IdealIndRenameBindData.addIdentity_25 h hpu 0 (1 / 2)).2
  rw [zero_add, RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop] at h1
  have h' : g • negCoordinateFiltration W I₀ ⊞₂ entropyFiltration W (submoduleSize I₀) = 0 := by rw [RadialMetricAction.boxMidIdentityEq]; exact h
  have h2 := (IdealIndRenameBindData.addIdentity_25 h' hx.symm (1 / 2) e).1
  rw [← h2, h1]

end ZeroFreeHalfPlane
