module
public import P.LogMeasureWeights.InterlacedWeightRecursion.HuDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {I₀ : Finset MixedAlphabetIndex} {g : mixedRenamingGroup}

private theorem submoduleMatrixSubmoduleSize_4 : IsClosedConvexNonempty {y : W.M.F | IsFixedByStabilizer (submoduleSize I₀) y} :=
  SmulBoxSpanDisjointUnionRightData.projIdentitySmul (submoduleMatrixIsClosed (X := W.M.F) (submoduleSize I₀)).1 (submoduleMatrixIsClosed (X := W.M.F) (submoduleSize I₀)).2

private theorem submoduleSizeEqZero_2 (hg : moveVar g (submoduleSize I₀) = submoduleSize I₀) (θ : ℝ≥0) :
    θ • (g • negCoordinateFiltration W I₀) ⊞₂ θ • entropyFiltration W (submoduleSize I₀) = 0 := by
  have h : entropyFiltration W (submoduleSize I₀) ⊞₂ g • negCoordinateFiltration W I₀ = 0 := submoduleSize_9 hg
  rw [← boxIdentity, boxMidIdentityEq, h, RadialMetricAction.valueEqZero_10]

private theorem submoduleSize_20 (hg : moveVar g (submoduleSize I₀) = submoduleSize I₀) {u : W.M.F} (hu : IsFixedByStabilizer (submoduleSize I₀) u) (θ : ℝ≥0) :
    IdealIndRenameBindData (θ • (g • negCoordinateFiltration W I₀)) (θ • entropyFiltration W (submoduleSize I₀)) u := by
  have h : conePairing u (entropyFiltration W (submoduleSize I₀)) + conePairing u (g • negCoordinateFiltration W I₀) = 0 := submoduleSize_8 hg hu
  show conePairing u (θ • (g • negCoordinateFiltration W I₀)) + conePairing u (θ • entropyFiltration W (submoduleSize I₀)) = 0
  rw [matrixIdentity_2, matrixIdentity_2]
  calc (θ : ℝ) * conePairing u (g • negCoordinateFiltration W I₀) + θ * conePairing u (entropyFiltration W (submoduleSize I₀))
      = θ * (conePairing u (entropyFiltration W (submoduleSize I₀)) + conePairing u (g • negCoordinateFiltration W I₀)) := by ring
    _ = 0 := by rw [h, mul_zero]

theorem DistSubmoduleSizeCondition.evalBoundInProof_4 {η r : ℝ} {u u' : W.M.F} (hu : DistSubmoduleSizeCondition I₀ η u) (h : dist u u' ≤ r) : DistSubmoduleSizeCondition I₀ (η + r) u' := by
  unfold DistSubmoduleSizeCondition at hu ⊢
  calc dist u' (projFixedByStabilizer (submoduleSize I₀) u') ≤ dist u' (projFixedByStabilizer (submoduleSize I₀) u) := distBound_14 submoduleMatrixSubmoduleSize_4 u' (projMembership submoduleMatrixSubmoduleSize_4 u)
    _ ≤ dist u' u + dist u (projFixedByStabilizer (submoduleSize I₀) u) := dist_triangle _ _ _
    _ ≤ η + r := by rw [dist_comm] at h; linarith

theorem DistSubmoduleSizeCondition.distBound_54 {η : ℝ} {u : W.M.F} (hu : DistSubmoduleSizeCondition I₀ η u) (hg : moveVar g (submoduleSize I₀) = submoduleSize I₀) :
    dist (g • u) u ≤ 2 * η := by
  have hp : IsFixedByStabilizer (submoduleSize I₀) (projFixedByStabilizer (submoduleSize I₀) u) := projMembership submoduleMatrixSubmoduleSize_4 u
  have hgp : g • projFixedByStabilizer (submoduleSize I₀) u = projFixedByStabilizer (submoduleSize I₀) u := hp g hg
  unfold DistSubmoduleSizeCondition at hu
  calc dist (g • u) u ≤ dist (g • u) (g • projFixedByStabilizer (submoduleSize I₀) u) + dist (g • projFixedByStabilizer (submoduleSize I₀) u) u := dist_triangle _ _ _
    _ = dist u (projFixedByStabilizer (submoduleSize I₀) u) + dist (projFixedByStabilizer (submoduleSize I₀) u) u := by rw [_root_.dist_smul, hgp]
    _ ≤ 2 * η := by rw [dist_comm (projFixedByStabilizer (submoduleSize I₀) u) u]; linarith

theorem distIdentity_123 (hg : moveVar g (submoduleSize I₀) = submoduleSize I₀) {u u' : W.M.F} (hu : IsFixedByStabilizer (submoduleSize I₀) u)
    (hu' : IsFixedByStabilizer (submoduleSize I₀) u') (θ : ℝ≥0) :
    dist (u ⊞₂ θ • (g • negCoordinateFiltration W I₀)) (u' ⊞₂ θ • (g • negCoordinateFiltration W I₀)) = dist u u' := by
  exact IdealIndRenameBindData.distBound (submoduleSizeEqZero_2 hg θ) (submoduleSize_20 hg hu θ) (submoduleSize_20 hg hu' θ)

theorem midIdentity_8 (hg : moveVar g (submoduleSize I₀) = submoduleSize I₀) {u u' : W.M.F} (hu : IsFixedByStabilizer (submoduleSize I₀) u)
    (hu' : IsFixedByStabilizer (submoduleSize I₀) u') (θ : ℝ≥0) :
    mid u u' ⊞₂ θ • (g • negCoordinateFiltration W I₀) = mid (u ⊞₂ θ • (g • negCoordinateFiltration W I₀)) (u' ⊞₂ θ • (g • negCoordinateFiltration W I₀)) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm : IsFixedByStabilizer (submoduleSize I₀) (geodesicPoint u u' (1 / 2)) := submoduleMatrixSubmoduleSize_4.convex u hu u' hu' _ ht
  unfold IsCompleteCAT0.mid
  apply pIdentity ht
  · rw [distIdentity_123 hg hu hm, distIdentity_123 hg hu hu', distIdentity_13 u u' ht]
  · rw [distIdentity_123 hg hm hu', distIdentity_123 hg hu hu', distIdentity_16 u u' ht]

theorem matrixBound_65 (hg : moveVar g (submoduleSize I₀) = submoduleSize I₀) {η : ℝ} {z y : W.M.F} (hz : DistSubmoduleSizeCondition I₀ η z)
    (θ : ℝ≥0) :
    conePairing (z ⊞₂ θ • (g • negCoordinateFiltration W I₀)) y ≤ conePairing z y - θ * conePairing (entropyFiltration W (submoduleSize I₀)) y + 2 * η * radius y := by
  have hz0Impl : IsFixedByStabilizer (submoduleSize I₀) (projFixedByStabilizer (submoduleSize I₀) z) := projMembership submoduleMatrixSubmoduleSize_4 z
  have hzzImpl : dist z (projFixedByStabilizer (submoduleSize I₀) z) ≤ η := hz
  have h1 := matrixLeDist y (z ⊞₂ θ • (g • negCoordinateFiltration W I₀)) (projFixedByStabilizer (submoduleSize I₀) z ⊞₂ θ • (g • negCoordinateFiltration W I₀))
  have h2 : dist (z ⊞₂ θ • (g • negCoordinateFiltration W I₀)) (projFixedByStabilizer (submoduleSize I₀) z ⊞₂ θ • (g • negCoordinateFiltration W I₀)) ≤ η := by
    have := distBound z (θ • (g • negCoordinateFiltration W I₀)) (projFixedByStabilizer (submoduleSize I₀) z) (θ • (g • negCoordinateFiltration W I₀))
    rw [dist_self, add_zero] at this
    linarith
  have h3 := matrixBound y (projFixedByStabilizer (submoduleSize I₀) z ⊞₂ θ • (g • negCoordinateFiltration W I₀)) (θ • entropyFiltration W (submoduleSize I₀))
  rw [IdealIndRenameBindData.equivEqZero (submoduleSizeEqZero_2 hg θ) (submoduleSize_20 hg hz0Impl θ), matrixIdentity_2] at h3
  have h4 := matrixLeDist y (projFixedByStabilizer (submoduleSize I₀) z) z
  rw [dist_comm] at h4
  have hy0 := valueNonneg y
  have h5 := mul_le_mul_of_nonneg_left h2 hy0
  have h6Impl := mul_le_mul_of_nonneg_left hzzImpl hy0
  rw [matrixIdentity (z ⊞₂ θ • (g • negCoordinateFiltration W I₀)) y, matrixIdentity z y, matrixIdentity (entropyFiltration W (submoduleSize I₀)) y]
  linarith

theorem existsLocDisjoint {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) :
    ∃ (B : FamElimInrDepNilData) (u : W.M.F), B.SetoidKerCondition Z ∧ SubmoduleMatrixSubmoduleSize u ∧ g • negCoordinateFiltration W I₀ = u ⊞₂ B.existsCharZeroIsAlgClosed W := by
  obtain ⟨I, hI⟩ := hZImpl.locInProof g⁻¹
  have hd : Disjoint I₀ (I \ I₀) := Finset.disjoint_sdiff
  have hU : I₀ ∪ (I \ I₀) = I₀ ∪ I := Finset.union_sdiff_self_eq_union
  have hF : IsDeterminedBy (moveVar g⁻¹ Z) (submoduleSize (I₀ ∪ (I \ I₀))) := fun ω ω' h =>
    hI (fun i hi => congrFun h ⟨i, by rw [hU]; exact Finset.mem_union_right _ hi⟩)
  have hIs : (FamElimInrDepNilData.cardLeMul (I₀ ∪ (I \ I₀))).Is (submoduleSize (I₀ ∪ (I \ I₀))) := ExportDependsOnTheory.setoidIff.2 rfl
  have hB : (FamElimInrDepNilData.cardLeMul (I₀ ∪ (I \ I₀))).SetoidKerCondition (moveVar g⁻¹ Z) := by
    show (FamElimInrDepNilData.cardLeMul (I₀ ∪ (I \ I₀))).existsArithmeticAbelianHeights ≤ Setoid.ker (moveVar g⁻¹ Z)
    rw [← hIs]
    intro a b hab
    exact hF a b hab
  have hB' := ExportDependsOnTheory.moveLoc_2 hB g
  rw [ExportDependsOnTheory.zIdentity_4] at hB'
  obtain ⟨I', hI'⟩ := (ExportDependsOnTheory.locSubmoduleSize (I \ I₀)).locInProof g
  refine ⟨(FamElimInrDepNilData.cardLeMul (I₀ ∪ (I \ I₀))).move g, g • entropyFiltration W (submoduleSize (I \ I₀)), hB', ⟨I', ?_⟩, ?_⟩
  · exact ((submoduleMatrix_3 (ExportDependsOnTheory.locSubmoduleSize (I \ I₀))).smul g).mono
      (fun ω ω' h => hI' (fun i hi => congrFun h ⟨i, hi⟩))
  · rw [unionIdentity hd, isometrySmulLipschitzWithEq]
    simp only [FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.move, FamElimInrDepNilData.cardLeMul, mul_one]

end ZeroFreeHalfPlane
