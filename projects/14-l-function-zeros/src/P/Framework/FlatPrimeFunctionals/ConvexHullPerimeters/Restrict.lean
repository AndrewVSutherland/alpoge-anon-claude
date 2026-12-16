module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat

@[expose] public section

open Finset Filter Topology TopologicalSpace
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PosIsBoundedTheory

def CondSuccCondition (δ : ℝ) (K K' : Set EuclideanPlane) : Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ

private theorem convexInProof_5 {K : Set EuclideanPlane} (hK : IsClosed K)
    (h : ∀ δ > 0, ∃ K' : Set EuclideanPlane, Convex ℝ K' ∧ CondSuccCondition δ K K' ∧ CondSuccCondition δ K' K) : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K', hK', h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', hqqImpl⟩ := h1 q hq
  obtain ⟨z, hz, distMvPolynomial⟩ := h2 _ (hK' hp' hq' ha hb hab)
  have hd := dist_add_add_le (a • p) (b • q) (a • p') (b • q')
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hd
  have hT := dist_triangle (a • p + b • q) (a • p' + b • q') z
  obtain rfl : b = 1 - a := by linarith
  exact ⟨z, hz, by nlinarith [mul_le_mul_of_nonneg_left hpp ha, mul_le_mul_of_nonneg_left hqqImpl hb]⟩

theorem isCompactGtFilter {ι : Type} (𝒰 : Ultrafilter ι) {L : Set EuclideanPlane} (hL : IsCompact L)
    (subringInProof_43 : ι → Set EuclideanPlane)
    (h : ∀ i, (subringInProof_43 i).Nonempty ∧ IsCompact (subringInProof_43 i) ∧ Convex ℝ (subringInProof_43 i) ∧ subringInProof_43 i ⊆ L) :
    ∃ K : Set EuclideanPlane, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), CondSuccCondition δ K (subringInProof_43 i) ∧ CondSuccCondition δ (subringInProof_43 i) K := by
  let f : ι → NonemptyCompacts EuclideanPlane := fun i => ⟨⟨subringInProof_43 i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨C, extInProof_5, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds
    (𝒰.map f) (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => (h i).2.2.2)))
  have key : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), CondSuccCondition δ C (subringInProof_43 i) ∧ CondSuccCondition δ (subringInProof_43 i) C := by
    intro δ hδ
    filter_upwards [hlim (Metric.ball_mem_nhds C hδ)] with i hi
    have hd : Metric.hausdorffDist (subringInProof_43 i) C < δ := hi
    have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (h i).1 C.nonempty
      (h i).2.1.isBounded C.isCompact.isBounded
    exact ⟨fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt' hp hd fin).imp
      fun q h => ⟨h.1, (dist_comm p q).trans_le h.2.le⟩,
      fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt hp hd fin).imp
        fun q h => ⟨h.1, h.2.le⟩⟩
  exact ⟨C, ⟨C.nonempty, C.isCompact, convexInProof_5 C.isCompact.isClosed fun δ hδ =>
    let ⟨i, hi⟩ := (key δ hδ).exists; ⟨subringInProof_43 i, (h i).2.2.1, hi⟩, extInProof_5⟩, key⟩

def restrictImpl_2 (c : EuclideanPlane) (τ : ℝ) (p : EuclideanPlane) : EuclideanPlane := (1 - τ) • p + τ • c

open Pointwise in
theorem restrictEqMul {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) (hNeInProof : K.Nonempty) (c : EuclideanPlane)
    {τ : ℝ} (hτ : τ ≤ 1) :
    sinInProof (restrictImpl_2 c τ '' K) = (1 - τ) * sinInProof K := by
  have himgImpl : restrictImpl_2 c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]; rfl
  rw [himgImpl, addIdentity_94 (hK.smul₀ _) Bornology.isBounded_singleton hNeInProof.smul_set
    (Set.singleton_nonempty _), mulIdentity_326 hK (by linarith), valueEqZero_55, add_zero]

private theorem addMemConvexHull {K : Set EuclideanPlane} (hNeInProof : K.Nonempty) : ∃ (S : Set EuclideanPlane) (c : EuclideanPlane) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, hspanImpl, hind⟩ := exists_affineIndependent ℝ EuclideanPlane K
  have hSneImpl : S.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => by
    obtain ⟨p, hp⟩ := hNeInProof
    simpa [← hspanImpl, h] using subset_affineSpan ℝ K hp
  obtain ⟨c, hc⟩ := (intrinsicInterior_nonempty (convex_convexHull ℝ S)).2 hSneImpl.convexHull
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have hKA : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, hspanImpl]; exact subset_affineSpan ℝ K
  refine ⟨S, y, r, (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance, hSK,
    by have := interior_subset hy; exact this, hr, fun p hp q hq t ht => ?_⟩
  exact hball (a := ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hKA hp) (hKA hq) y.2⟩)
    (by simpa [Subtype.dist_eq, dist_eq_norm] using ht)

theorem restrictInclusion {K : Set EuclideanPlane} (hNeInProof : K.Nonempty) (hK : IsCompact K)
    (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset EuclideanPlane, S.Nonempty ∧ (S : Set EuclideanPlane) ⊆ K ∧
      restrictImpl_2 c τ '' K ⊆ convexHull ℝ (S : Set EuclideanPlane) := by
  obtain ⟨S₀, c, r, hCardIdentity_4, hConvexHull_2, hc₀, hr, hS⟩ := addMemConvexHull hNeInProof
  refine ⟨c, convexHull_min hConvexHull_2 hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, extInProof_15, hN, hcov⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  refine ⟨hN.toFinset ∪ hCardIdentity_4.toFinset, by simpa using Or.inr (convexHull_nonempty_iff.1 ⟨c, hc₀⟩),
    by simpa using Set.union_subset extInProof_15 hConvexHull_2, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
  rw [Metric.mem_ball] at hpq
  have ht : 0 ≤ (1 - τ) / τ := div_nonneg (by linarith) hτ.le
  have hValuationEqLeMaxRight : τ * ((1 - τ) / τ) = 1 - τ := by field_simp
  have hw := hS p hp q (extInProof_15 hq) ((1 - τ) / τ) (by
    rw [norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm]
    nlinarith [mul_le_mul_of_nonneg_left hpq.le ht, mul_pos hτ hr,
      (by field_simp : (1 - τ) / τ * (τ * r) = (1 - τ) * r)])
  have heq : restrictImpl_2 c τ p = (1 - τ) • q + τ • (((1 - τ) / τ) • (p - q) + c) := by
    rw [restrictImpl_2, smul_add, smul_smul, hValuationEqLeMaxRight, smul_sub]; abel
  rw [heq]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp [hq]))
    (convexHull_mono (by simp) hw) (by linarith) hτ.le
    (by ring)

end ArithmeticProofFramework.FlatRealization.PosIsBoundedTheory
