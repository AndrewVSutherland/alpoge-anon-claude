module

public import P.Framework.SubmoduleSystems.CAT0Geometry.ClosureGtProj
import P.MetricUltralimits.CAT0Ultralimits.MetricSpaceDist

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceConvexTheory
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

section distInProof_18
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem distBound_36 (z : X) : dist z (distBoundInter s w x) ^ 2 + ∑ i ∈ s, w i * dist (distBoundInter s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  (distBound_50 s w x).choose_spec h0 h1 z

theorem distBound_107 (z : X) :
    ∑ i ∈ s, w i * dist (distBoundInter s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  linarith [distBound_36 s w x h0 h1 z, sq_nonneg (dist z (distBoundInter s w x))]

theorem bIdentity_20 {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (distBoundInter s w x) (x i) ^ 2) :
    b = distBoundInter s w x :=
  xEqY_18 (by linarith [distBound_36 s w x h0 h1 b])

theorem kMembership_3 {K : Set X} (hK : IsClosedConvexNonempty K) (hx : ∀ i ∈ s, x i ∈ K) : distBoundInter s w x ∈ K := by
  have hp := projLeDist hK (distBoundInter s w x)
  have h : proj K (distBoundInter s w x) = distBoundInter s w x := by
    refine bIdentity_20 s w x h0 h1 (Finset.sum_le_sum fun i hi => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (h0 i hi)
    linarith [hp.2 (x i) (hx i hi), sq_nonneg (dist (distBoundInter s w x) (proj K (distBoundInter s w x)))]
  rw [← h]
  exact hp.1

theorem kMembershipRangeGt {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) :
    f (distBoundInter s w x) = distBoundInter s w fun i => f (x i) := by
  obtain ⟨c, hc⟩ := kMembership_3 s w (fun i => f (x i)) h0 h1 (rangeInProof_23 hf) fun i _ => ⟨x i, rfl⟩
  refine bIdentity_20 s w _ h0 h1 ?_
  rw [← hc]
  simp only [hf.dist_eq]
  exact distBound_107 s w x h0 h1 c

theorem distBound_58 (y : ι → X) :
    dist (distBoundInter s w x) (distBoundInter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  have hx := distBound_36 s w x h0 h1 (distBoundInter s w y)
  have hy := distBound_36 s w y h0 h1 (distBoundInter s w x)
  have key : ∑ i ∈ s, w i * (dist (distBoundInter s w y) (x i) ^ 2 + dist (distBoundInter s w x) (y i) ^ 2 -
      dist (distBoundInter s w x) (x i) ^ 2 - dist (distBoundInter s w y) (y i) ^ 2) ≤
      ∑ i ∈ s, w i * (2 * dist (distBoundInter s w x) (distBoundInter s w y) * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (by linarith [distBound_4 (distBoundInter s w x) (distBoundInter s w y) (x i) (y i)]) (h0 i hi)
  have hr : ∑ i ∈ s, w i * (2 * dist (distBoundInter s w x) (distBoundInter s w y) * dist (x i) (y i)) =
      2 * dist (distBoundInter s w x) (distBoundInter s w y) * ∑ i ∈ s, w i * dist (x i) (y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key
  rw [dist_comm (distBoundInter s w y)] at hx
  refine dLeR (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  linarith

theorem sumEquivBIdentityGt {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    distBoundInter t (fun k => w (e k)) (fun k => x (e k)) = distBoundInter s w x := by
  have h0Impl : ∀ k ∈ t, 0 ≤ w (e k) := fun k hk => h0 _ ((he k).1 hk)
  have h1Impl : ∑ k ∈ t, w (e k) = 1 := by
    rw [← h1]
    exact Finset.sum_equiv e he fun _ _ => rfl
  have hs : ∀ z : X, ∑ k ∈ t, w (e k) * dist z (x (e k)) ^ 2 = ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
    fun z => Finset.sum_equiv e he fun _ _ => rfl
  refine bIdentity_20 s w x h0 h1 ?_
  rw [← hs, ← hs]
  exact distBound_107 t (fun k => w (e k)) (fun k => x (e k)) h0Impl h1Impl (distBoundInter s w x)

end distInProof_18

end ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceConvexTheory
