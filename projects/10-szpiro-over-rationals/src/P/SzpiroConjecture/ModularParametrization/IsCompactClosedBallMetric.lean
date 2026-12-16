module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

namespace MeromorphicOnMetricCondition_2

theorem xMemT_6 {u : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hu : ∀ x ∈ K, MeromorphicAt u x) :
    ∃ t : Finset ℂ, (∀ x ∈ t, x ∈ K) ∧ ∀ x ∈ K, ¬ AnalyticAt ℂ u x → x ∈ t := by
  obtain ⟨t, htKImpl, hcov⟩ := hK.elim_nhds_subcover (fun x ↦ {y | y ≠ x → AnalyticAt ℂ u y})
    (fun x hx ↦ by
      have h := (hu x hx).eventually_analyticAt
      rw [eventually_nhdsWithin_iff] at h
      exact h)
  refine ⟨t, htKImpl, fun x hx hna ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
  by_contra hxt
  exact hna (hxy fun h ↦ hxt (h ▸ hy))

end MeromorphicOnMetricCondition_2

open MeromorphicOnMetricCondition_2

theorem isCompactClosedBallMetric : MeromorphicOnMetricCondition_2 := by
  classical
  intro u r hu hu0 hr
  obtain ⟨t, htKImpl, ht⟩ := xMemT_6 (isCompact_closedBall (0 : ℂ) r)
    (fun x hx ↦ hu x (Metric.closedBall_subset_ball hr hx))
  set T := t.filter fun x ↦ ¬ AnalyticAt ℂ u x with hT
  have hTne : ∀ s ∈ T, s ≠ 0 := by
    intro s hs h
    rw [hT, Finset.mem_filter] at hs
    exact hs.2 (h ▸ hu0)
  have hAnalyticAtEqBy_9 : ∀ s ∈ T, ∃ n : ℕ, AnalyticAt ℂ (fun z ↦ (z - s) ^ n • u z) s := by
    intro s hs
    rw [hT, Finset.mem_filter] at hs
    exact hu s (Metric.closedBall_subset_ball hr (htKImpl s hs.1))
  choose! n hn using hAnalyticAtEqBy_9
  let B : Polynomial ℂ := ∏ s ∈ T, (1 - Polynomial.C s⁻¹ * Polynomial.X) ^ n s
  have hB : ∀ q : ℂ, B.eval q = ∏ s ∈ T, (1 - s⁻¹ * q) ^ n s := by
    intro q
    simp [B, Polynomial.eval_prod]
  refine ⟨B, fun q ↦ (∏ s ∈ T, (1 - s⁻¹ * q) ^ n s) * u q, by simp [hB], ?_,
    fun q _ _ ↦ by rw [hB]⟩
  intro p hp
  by_cases hpa : AnalyticAt ℂ u p
  · fun_prop
  have hpT : p ∈ T := by
    rw [hT, Finset.mem_filter]
    exact ⟨ht p hp hpa, hpa⟩
  have hp0 := hTne p hpT
  have key : ∀ q : ℂ, 1 - p⁻¹ * q = -p⁻¹ * (q - p) := by
    intro q
    rw [mul_sub, neg_mul, neg_mul, inv_mul_cancel₀ hp0]
    ring
  have hsplit : (fun q ↦ (∏ s ∈ T, (1 - s⁻¹ * q) ^ n s) * u q) = fun q ↦
      (-p⁻¹) ^ n p * ((q - p) ^ n p • u q) * ∏ s ∈ T.erase p, (1 - s⁻¹ * q) ^ n s := by
    funext q
    rw [← Finset.mul_prod_erase T _ hpT, key, mul_pow, smul_eq_mul]
    ring
  rw [hsplit]
  have h1 := hn p hpT
  fun_prop

end Corollaries
