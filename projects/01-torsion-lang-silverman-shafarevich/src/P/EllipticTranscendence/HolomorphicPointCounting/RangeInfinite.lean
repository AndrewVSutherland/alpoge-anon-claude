import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.BallDifferentiableOn

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthBallTheory

open Complex Metric Polynomial

theorem singleIdentity_9 (u v : ℂ) : JInvariantUnlikelyIntersections.eeImpl (u + v) = JInvariantUnlikelyIntersections.eeImpl u * JInvariantUnlikelyIntersections.eeImpl v := by
  unfold JInvariantUnlikelyIntersections.eeImpl
  rw [mul_add, Complex.exp_add]

theorem mulEqPow_15 (k : ℕ) (v : ℂ) : JInvariantUnlikelyIntersections.eeImpl ((k : ℂ) * v) = JInvariantUnlikelyIntersections.eeImpl v ^ k := by
  unfold JInvariantUnlikelyIntersections.eeImpl
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem addIdentity_1114 (u : ℂ) (m : ℕ) : JInvariantUnlikelyIntersections.eeImpl (u + m) = JInvariantUnlikelyIntersections.eeImpl u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, ← add_assoc, JInvariantUnlikelyIntersections.addIdentity_566, ih]

theorem ballMembership_2 {u : ℂ} (hu : u ∈ JInvariantUnlikelyIntersections.HsInProof) : JInvariantUnlikelyIntersections.eeImpl u ∈ ball (0 : ℂ) 1 := by
  have h : 0 < u.im := hu
  rw [mem_ball_zero_iff, JInvariantUnlikelyIntersections.normEqExp]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    _ = 1 := Real.exp_zero

theorem differentiableInProof_9 : Differentiable ℂ JInvariantUnlikelyIntersections.eeImpl := by
  unfold JInvariantUnlikelyIntersections.eeImpl
  fun_prop

theorem rangeGtInfinite : (Set.range (fun m : ℕ => JInvariantUnlikelyIntersections.eeImpl (Complex.I * ((m : ℂ) + 1)))).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b hab
  have h := congrArg (fun z : ℂ => ‖z‖) hab
  simp only [JInvariantUnlikelyIntersections.normEqExp] at h
  have h2 := Real.exp_injective h
  have hpi := Real.pi_pos
  simpa [hpi.ne'] using h2

theorem valueEqZero_790 {δ : ℕ} (c : Fin (δ + 1) → ℂ) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ z ∈ S, ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  set p : ℂ[X] := ∑ i : Fin (δ + 1), C (c i) * X ^ (i : ℕ) with hp
  have logHeightLeFinrank : ∀ z, p.eval z = ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) := by
    intro z
    simp [hp, eval_finsetSum]
  have h0 : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    exact hS.mono (fun z hz => by
      show p.IsRoot z
      rw [IsRoot, logHeightLeFinrank]
      exact h z hz)
  intro i
  have hc := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h0
  simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    rw [if_neg]
    exact fun h => hj (Fin.ext h.symm)
  · simp

end JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthBallTheory

namespace JInvariantUnlikelyIntersections.A

open JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthBallTheory

theorem rangeInfinite : JInvariantUnlikelyIntersections.A.BallCondition_10 := by
  intro δ φ h i u hu
  have hS : (Set.range (fun m : ℕ => u + (m : ℂ))).Infinite :=
    Set.infinite_range_of_injective (fun a b hab => by simpa using hab)
  refine valueEqZero_790 (fun i => φ i (JInvariantUnlikelyIntersections.eeImpl u)) _ hS ?_ i
  rintro z ⟨m, rfl⟩
  have hm : u + (m : ℂ) ∈ JInvariantUnlikelyIntersections.HsInProof := by
    have h0 : 0 < u.im := hu
    show 0 < (u + (m : ℂ)).im
    simpa using h0
  have hz := h _ hm
  rw [addIdentity_1114] at hz
  rw [← hz]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end JInvariantUnlikelyIntersections.A
