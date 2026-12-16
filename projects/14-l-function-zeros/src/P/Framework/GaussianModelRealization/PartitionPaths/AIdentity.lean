module
public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
public import P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialIffMatrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SdiffDisjointDisjointSdiffTheory
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [IsCompleteCAT0 X] [MulAction (renamingGroup MixedAlphabetIndex) X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X]

abbrev aIdentity_16 (X : Type) [MulAction (renamingGroup MixedAlphabetIndex) X] (Z : SamplePartition MixedAlphabetIndex) : Set X := MulAction.fixedPoints (adjoinLeSubmodule Z) X
omit [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X] in
private theorem mulActionIff {H : Subgroup (renamingGroup MixedAlphabetIndex)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p :=
  ⟨fun hp g hg => hp ⟨g, hg⟩, fun hp g => hp g g.2⟩
omit [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X] in
private theorem mulActionInclusion {H H' : Subgroup (renamingGroup MixedAlphabetIndex)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => mulActionIff.2 fun g hg => mulActionIff.1 hp g (h hg)
private theorem mulActionFixedPoints_2 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (H : Subgroup (renamingGroup MixedAlphabetIndex)) :
    IsClosedConvexNonempty (MulAction.fixedPoints H X) := by
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X (g : renamingGroup MixedAlphabetIndex)⟩
  exact mulActionFixedPoints (let ⟨x, hx⟩ := h; ⟨x, mulActionIff.2 fun g _ => hx g⟩)
private theorem projIdentity_14 {K K' : Set X} (hK : IsClosedConvexNonempty K) (g : renamingGroup MixedAlphabetIndex) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  rw [projIdentity_5 (isometry_smul X g) hK p]
  congr 1
  ext y
  rw [Set.image_smul, Set.mem_smul_set_iff_inv_smul_mem, ← e, smul_inv_smul]
private theorem projIdentity_11 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) {H : Subgroup (renamingGroup MixedAlphabetIndex)}
    {s : renamingGroup MixedAlphabetIndex} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  have e : ∀ y, s • y ∈ MulAction.fixedPoints H X ↔ y ∈ MulAction.fixedPoints H X := fun y => by
    simp only [mulActionIff]
    exact ⟨fun hy g hg => smul_left_cancel s (by rw [← mul_smul, comm g hg, mul_smul, hy g hg]),
      fun hy g hg => by rw [← mul_smul, ← comm g hg, mul_smul, hy g hg]⟩
  rw [← projIdentity_14 (mulActionFixedPoints_2 h H) s e p, hp]
omit [IsCompleteCAT0 X] in
private theorem distBound_54 {g s : renamingGroup MixedAlphabetIndex} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have h1 := dist_triangle (s • q) (s • q'') q
  have h2 := dist_triangle ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) (s • q)
  rw [_root_.dist_smul, hs, dist_comm q] at h1
  rw [_root_.dist_smul, hq, ← mul_smul, inv_mul_cancel_right, mul_smul, _root_.dist_smul, dist_comm q] at h2
  linarith
private theorem projMemAIdentity_2 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) {I I' : Finset MixedAlphabetIndex} {p : X}
    (hp : p ∈ aIdentity_16 X (coordinatePartition I')) :
    proj (⋂ S, MulAction.fixedPoints (mvPolynomialIffMatrix I I' S) X) p ∈ aIdentity_16 X (coordinatePartition (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (mvPolynomialIffMatrix I I' S) X).Nonempty :=
    let ⟨x, hx⟩ := h; ⟨x, Set.mem_iInter.2 fun S => mulActionIff.2 fun g _ => hx g⟩
  have hq := projMembership (IsClosedConvexNonempty.memIInter (fun S => mulActionFixedPoints_2 h _) ne) p
  have lim := (tendsto_iff_dist_tendsto_zero.1
    (tendstoGtProj (fun S => mulActionFixedPoints_2 h _) (fun _ _ hST => mulActionInclusion (monotoneInProof_23 hST)) ne p)).const_mul (4 : ℝ)
  rw [mul_zero] at lim
  refine mulActionIff.2 fun g hg => dist_le_zero.1 (ge_of_tendsto' lim fun S => ?_)
  obtain ⟨s, hs, comm, S', hS'⟩ := sMemValuationBound S hg
  exact distBound_54 (mulActionIff.1 (Set.mem_iInter.1 hq S') _ hS')
    (projIdentity_11 h comm (mulActionIff.1 hp s hs))
theorem projIdentity_13 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty)
    (I I' : Finset MixedAlphabetIndex) (p : X) (hp : p ∈ MulAction.fixedPoints (adjoinLeSubmodule (coordinatePartition I')) X) :
    proj (MulAction.fixedPoints (adjoinLeSubmodule (coordinatePartition I)) X) p =
      proj (MulAction.fixedPoints (adjoinLeSubmodule (coordinatePartition (I ∩ I'))) X) p := by
  have hinImpl := projMemAIdentity_2 (I := I) h hp
  have hAIdentityIdentity_2 : aIdentity_16 X (coordinatePartition (I ∩ I')) ⊆ ⋂ S, MulAction.fixedPoints (mvPolynomialIffMatrix I I' S) X :=
    Set.subset_iInter fun S => mulActionInclusion inf_le_left
  have hK := IsClosedConvexNonempty.memIInter (fun S => mulActionFixedPoints_2 h _) ⟨_, hAIdentityIdentity_2 hinImpl⟩
  exact (projIdentity_4 (mulActionFixedPoints_2 h _) hK (Set.subset_iInter fun S => mulActionInclusion (valuationBoundBound_6 S))
    (mulActionInclusion (renamingLe (valuationBoundBound Finset.inter_subset_left)) hinImpl)).trans
    (projIdentity_4 (mulActionFixedPoints_2 h _) hK hAIdentityIdentity_2 hinImpl).symm
theorem aIdentity_37 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (Z : SamplePartition MixedAlphabetIndex) : IsClosedConvexNonempty (aIdentity_16 X Z) :=
  mulActionFixedPoints_2 h (adjoinLeSubmodule Z)
omit [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X] in
theorem aIdentityInclusion {Z Z' : SamplePartition MixedAlphabetIndex} (h : Z ≤ Z') : aIdentity_16 X Z' ⊆ aIdentity_16 X Z := mulActionInclusion (renamingLe h)
omit [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X] in
theorem aIdentityEqMulAction : aIdentity_16 X (coordinatePartition ∅) = MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X :=
  Set.ext fun _ => ⟨fun hp g => hp ⟨g, fun _ => funext fun n => (Finset.notMem_empty _ n.2).elim⟩,
    fun hp => mulActionIff.2 fun g _ => hp g⟩
theorem aIdentityIdentity_4 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (I I' : Finset MixedAlphabetIndex) :
    aIdentity_16 X (coordinatePartition I) ∩ aIdentity_16 X (coordinatePartition I') = aIdentity_16 X (coordinatePartition (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p ⟨h1, h2⟩ => ?_) (Set.subset_inter
    (aIdentityInclusion (valuationBoundBound Finset.inter_subset_left)) (aIdentityInclusion (valuationBoundBound Finset.inter_subset_right)))
  rw [← projEqX (aIdentity_37 h (coordinatePartition I)) h1, projIdentity_13 h I I' p h2]
  exact projMembership (aIdentity_37 h _) p
theorem distBound_114 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (I I' : Finset MixedAlphabetIndex) (p : X) :
    dist p (proj (aIdentity_16 X (coordinatePartition (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (aIdentity_16 X (coordinatePartition I)) p) ^ 2 + dist p (proj (aIdentity_16 X (coordinatePartition I')) p) ^ 2 := by
  have hb := projMembership (aIdentity_37 h (coordinatePartition (I ∩ I'))) (proj (aIdentity_16 X (coordinatePartition I')) p)
  rw [← projIdentity_13 h I I' _ (projMembership (aIdentity_37 h _) p)] at hb
  exact (pow_le_pow_left₀ dist_nonneg (distBound_14 (aIdentity_37 h _) p hb) 2).trans
    (distBound_101 (aIdentity_37 h (coordinatePartition I)) p _)
theorem distLeR_5 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (Z : SamplePartition MixedAlphabetIndex) (p : X) (r : ℝ)
    (hr : ∀ g ∈ adjoinLeSubmodule Z, dist (g • p) p ≤ r) : dist p (proj (aIdentity_16 X Z) p) ≤ r := by
  have : IsIsometricSMul (adjoinLeSubmodule Z) X := ⟨fun g => isometry_smul X (g : renamingGroup MixedAlphabetIndex)⟩
  obtain ⟨q, hq, hd⟩ := distLeR (G := adjoinLeSubmodule Z) p r fun g => hr g g.2
  exact (distBound_14 (aIdentity_37 h Z) p hq).trans ((dist_comm p q).trans_le hd)

end ArithmeticProofFramework
