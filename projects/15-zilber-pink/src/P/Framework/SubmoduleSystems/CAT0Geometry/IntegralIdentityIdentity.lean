module

public import P.Framework.SubmoduleSystems.CAT0Geometry.Isometry
import P.Framework.SubmoduleSystems.CAT0Geometry.IsLUBLeDist
import P.Framework.SubmoduleSystems.CAT0Geometry.InstCompleteSpaceSub

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Point
variable {L : Type*} [Lattice L] [ShiftLattice L]
theorem iccHaveI : IsCompleteCAT0 (L2Point L) := by
  refine { toCompleteSpace := LatticeIntegralIntervalSubLeftTheory.instCompleteSpaceSub, exists_mid_dist_sq_le := fun F G => ?_ }
  obtain ⟨M, -, hM⟩ := LatticeIntegralIntervalSubLeftTheory.isLUBLeDist F G (τ := 1 / 2) (by norm_num)
  exact ⟨M, fun H => by have := hM H; linarith⟩
instance : IsCompleteCAT0 (L2Point L) := iccHaveI

private theorem pIdentity_9 {F G M : L2Point L} {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hM : ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2
      - τ * (1 - τ) * dist F G ^ 2) : M = IsCompleteCAT0.geodesicPoint F G τ := by
  have h1 := hM F
  have h2 := hM G
  simp only [dist_self] at h1 h2
  rw [dist_comm G F] at h2
  have d0 := dist_nonneg (x := F) (y := G)
  apply IsCompleteCAT0.pIdentity hτ
  · refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg hτ.1 d0) two_ne_zero).1 ?_
    linarith
  · rw [dist_comm]
    refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (by linarith [hτ.2]) d0)
      two_ne_zero).1 ?_
    linarith

theorem isLUBGtShift (F G : L2Point L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => ShiftLattice.shift (τ * s) F.pt ⊓ ShiftLattice.shift (-(1 - τ) * s) G.pt)
    (IsCompleteCAT0.geodesicPoint F G τ).pt := by
  obtain ⟨M, hl, hM⟩ := LatticeIntegralIntervalSubLeftTheory.isLUBLeDist F G h
  rwa [← pIdentity_9 h hM]
theorem integralIdentityIdentity_36 (F G : L2Point L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (IsCompleteCAT0.geodesicPoint F G τ).integralIdentity = (1 - τ) * F.integralIdentity + τ * G.integralIdentity := by
  set M := IsCompleteCAT0.geodesicPoint F G τ
  have hF : dist M F = τ * dist F G := by rw [dist_comm]; exact IsCompleteCAT0.distIdentity_13 F G h
  have hG : dist M G = (1 - τ) * dist F G := IsCompleteCAT0.distIdentity_16 F G h
  have key : ∀ s : ℝ, 0 ≤ 2 * s * (M.integralIdentity - ((1 - τ) * F.integralIdentity + τ * G.integralIdentity)) := fun s => by
    have c := IsCompleteCAT0.dist_sq_geodesicPoint_le F G (M.shift s) h
    rw [distIdentity_43, distIdentity_43, distIdentity_43, dist_self, hF, hG] at c
    nlinarith
  have a := key 1
  have b := key (-1)
  linarith
theorem integralIdentityIdentity_5 {c : ℝ} (ne : ∃ F : L2Point L, F.integralIdentity = c) :
    IsCompleteCAT0.IsClosedConvexNonempty {F : L2Point L | F.integralIdentity = c} := by
  refine ⟨isClosed_eq continuousIntegralIdentity continuous_const, ?_, ne⟩
  intro F hF G hG t ht
  simp only [Set.mem_ofPred_eq] at hF hG ⊢
  rw [integralIdentityIdentity_36 F G ht, hF, hG]
  ring
end L2Point

end ArithmeticProofFramework
