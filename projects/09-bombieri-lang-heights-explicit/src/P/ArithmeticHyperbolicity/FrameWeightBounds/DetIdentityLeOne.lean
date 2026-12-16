import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.MBound

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.ContDiffAtLogContDiffNormSqTheory

theorem detIdentityLeOne (hL : SpaceContDiffAtCondition) (hG : ClosedBallContDiffAtCondition) (fderivInProof_19 : DepLamAllDepData) {N : ℕ} {X : ℂ → Space N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1) : ∀ z ∈ closedBall (0 : ℂ) 1, detIdentity (X z) ≤ 1 := by
  have hpos : ∀ y : Space N, y ≠ 0 → 0 < detIdentity y := by
    intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have differentiableOnEqExp : ∀ y : Space N, y ≠ 0 → ContDiffAt ℝ 2 (fun w : Space N => Real.log (detIdentity w)) y := by
    intro y hy
    have hn : ContDiff ℝ 2 (detIdentity : Space N → ℝ) := by
      unfold detIdentity
      exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact (Real.contDiffAt_log.mpr (hpos y hy).ne').comp y hn.contDiffAt
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => Real.log (detIdentity (X t))) z := by
    intro z hz
    exact (differentiableOnEqExp (X z) (h0 z hz)).comp z ((hX z hz).restrictScalars.contDiffAt)
  have hBallMembership_4 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ fderivInProof (fun t => Real.log (detIdentity (X t))) z 1 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h := hL.2.1 ℂ (Space N) (fun w => Real.log (detIdentity w)) X z 1 (differentiableOnEqExp (X z) (h0 z hz')) (hX z hz')
    rw [show (fun t => Real.log (detIdentity (X t))) = (fun w => Real.log (detIdentity w)) ∘ X from rfl, h]
    have hg := ((fderivInProof_19 N 0).2 (X z) (h0 z hz')).2 (fderiv ℂ X z 1)
    rw [hg.1]
    exact hg.2.1
  have hM : ∀ z ∈ sphere (0 : ℂ) 1, Real.log (detIdentity (X z)) ≤ 0 := by
    intro z hz
    rw [h1 z hz, Real.log_one]
  intro z hz
  have h := CircleAverageMonoOnOfLeCircleOneImTheory.mBound_9 hL hG hu hBallMembership_4 hM z hz
  by_contra hc
  exact absurd h (not_le.mpr (Real.log_pos (not_le.mp hc)))

end Arithmetic.Hyperbolic.ContDiffAtLogContDiffNormSqTheory
