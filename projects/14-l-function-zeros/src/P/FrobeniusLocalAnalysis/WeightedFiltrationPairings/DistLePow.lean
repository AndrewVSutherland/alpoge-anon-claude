module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ENNRealLeBall
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ArtinLSeries.LocalImpl.MetricSpaceDivPowTheory
open ArithmeticProofFramework ArithmeticProofFramework.IsCompleteCAT0

variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X] [Nonempty X] {ι : Type*}

omit [Nonempty X] in
theorem metricClosedBall (x : X) {r : ℝ} (hr : 0 ≤ r) : IsClosedConvexNonempty (Metric.closedBall x r) where
  closed := Metric.isClosed_closedBall
  convex := by
    intro p hp q hq t ht
    have h := dist_sq_geodesicPoint_le p q x ht
    rw [Metric.mem_closedBall, dist_comm] at hp hq ⊢
    have hp2 : dist x p ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hp 2
    have hq2Impl : dist x q ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hq 2
    have ht0Impl : 0 ≤ t := ht.1
    have ht1Impl : 0 ≤ 1 - t := by linarith [ht.2]
    have hpq : 0 ≤ t * (1 - t) * dist p q ^ 2 := by positivity
    have h2 : dist x (geodesicPoint p q t) ^ 2 ≤ r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hp2 ht1Impl, mul_le_mul_of_nonneg_left hq2Impl ht0Impl]
    exact (pow_le_pow_iff_left₀ dist_nonneg hr (by norm_num)).1 h2
  ne := ⟨x, Metric.mem_closedBall_self hr⟩

theorem distLePow_61 {K : Set X} (hK : IsClosedConvexNonempty K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) {β : ι → X → ℝ} {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hlip : ∀ k ∈ s, ∀ p ∈ K, ∀ q ∈ K, |β k p - β k q| ≤ Real.sqrt (ρ + δ) * dist p q)
    (spanUniv_33 : ∑ k ∈ s, β k (eNNRealLeBall s x) ≤ (s.card : ℝ) * ε) (hβ : ∀ k ∈ s, A * ρ - ε ≤ β k (x k))
    {x' : X} (hx' : x' ∈ K) (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (eNNRealLeBall s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  have hpos : 0 < ρ + δ := by linarith
  have hL : 0 < Real.sqrt (ρ + δ) := Real.sqrt_pos.2 hpos
  have hSqrtEqSqSqrt_2 : Real.sqrt (ρ + δ) ^ 2 = ρ + δ := Real.sq_sqrt hpos.le
  rcases le_or_gt (2 * ε) (A * ρ) with ha | ha
  · have h := distLePow_47 hK hs hx hL hlip spanUniv_33 hβ ha hD
    refine h.trans ?_
    rw [mul_pow, hSqrtEqSqSqrt_2, div_pow, hSqrtEqSqSqrt_2]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hρ), mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hδ.le),
      mul_nonneg (mul_nonneg hA hε) hδ.le, mul_nonneg hε hε]
  · have hr : 0 ≤ A * Real.sqrt (ρ + δ) := mul_nonneg hA hL.le
    have hB := metricClosedBall x' hr
    have depInProof_135 : IsClosedConvexNonempty (K ∩ Metric.closedBall x' (A * Real.sqrt (ρ + δ))) :=
      hK.aevalIdentity_24 hB ⟨x', hx', Metric.mem_closedBall_self hr⟩
    have hm := kMembership_11 depInProof_135 hs (fun k hk => ⟨hx k hk, by rw [Metric.mem_closedBall, dist_comm]; exact hD k hk⟩)
    have hd : dist (eNNRealLeBall s x) x' ≤ A * Real.sqrt (ρ + δ) := hm.2
    have hd2Impl : dist (eNNRealLeBall s x) x' ^ 2 ≤ (A * Real.sqrt (ρ + δ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    rw [mul_pow, hSqrtEqSqSqrt_2] at hd2Impl
    have : A * (A * ρ) ≤ A * (2 * ε) := mul_le_mul_of_nonneg_left ha.le hA
    nlinarith [mul_nonneg (mul_nonneg hA hA) hδ.le]

theorem distLePow_38 {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) [Nonempty v.T.toLatticeSystem.X] {s : Finset ι}
    (hs : s.Nonempty) (c : ι → L2Filtration 𝔏) (cm : L2Filtration 𝔏) (x : ι → v.T.toLatticeSystem.X)
    (hx : ∀ k ∈ s, x k ∈ v.B ∧ v.integralIdentity (x k) = 0) {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hA : 0 ≤ A) (hc : ∀ k ∈ s, dist (c k) cm ≤ Real.sqrt (ρ + δ))
    (spanUniv_33 : ∑ k ∈ s, (v.b (c k) (eNNRealLeBall s x) - v.b cm (eNNRealLeBall s x)) ≤ (s.card : ℝ) * ε)
    (hβ : ∀ k ∈ s, A * ρ - ε ≤ v.b (c k) (x k) - v.b cm (x k))
    {x' : v.T.toLatticeSystem.X} (hx' : x' ∈ v.B ∧ v.integralIdentity x' = 0)
    (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (eNNRealLeBall s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  refine distLePow_61 (K := {n ∈ v.B | v.integralIdentity n = 0}) (β := fun k n => v.b (c k) n - v.b cm n)
    v.integralIdentityIdentity_5 hs hx hρ hδ hε hA ?_ spanUniv_33 hβ hx' hD
  intro k hk p hp q hq
  have h := (v.integralIdentityIdentity (c k) cm).2.2.2.2 p q hp.2 hq.2
  have h2 : dist (c k).shiftByNegFirstMoment cm.shiftByNegFirstMoment ≤ Real.sqrt (ρ + δ) := (L2Filtration.distBound_2 v.totalRank_eq_one _ _).trans (hc k hk)
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

end ArtinLSeries.LocalImpl.MetricSpaceDivPowTheory

end
