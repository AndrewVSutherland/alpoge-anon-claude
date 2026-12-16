import Mathlib

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.DeprecatedContDiffTheory
open Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem xEqY_49 {A : E →L[ℂ] E} (h : ∀ Δ, ‖A Δ‖ ≤ 1 / 2 * ‖Δ‖) {x y : E} (e : x + A x = y + A y) : x = y := by
  have h1 : A (x - y) = -(x - y) := by
    rw [map_sub, neg_sub, sub_eq_sub_iff_add_eq_add, add_comm]; exact e
  have h2 := h (x - y)
  rw [h1, norm_neg] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

theorem fderivIdentity {R : Set E} {ψ : E → E} {ρ : ℝ} (ackBound_4 : 0 < ρ)
    (h : ∀ v ∈ R, AnalyticAt ℂ ψ v ∧ ‖ψ v‖ ≤ ρ / 16 ∧ ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖) :
    ∃ τ : E → E, ∀ σ, closedBall σ ρ ⊆ R → AnalyticAt ℂ τ σ ∧ τ σ ∈ closedBall σ ρ ∧ τ σ + ψ (τ σ) = σ ∧
      ∀ v ∈ R, v + ψ v = σ → τ σ = v := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨id, fun σ _ => ⟨analyticAt_id, mem_closedBall_self ackBound_4.le, Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩⟩
  have := FiniteDimensional.complete ℂ E
  let s := interior {v | ball v (ρ / 4) ⊆ R}
  have matrixInProof_54 : ∀ v ∈ s, v ∈ R := fun v hvImpl => interior_subset hvImpl (mem_ball_self (by positivity))
  have ap : ApproximatesLinearOn (fun v => v + ψ v) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) s (1 / 2) := by
    intro x hx y hy
    rw [show x + ψ x - (y + ψ y) - (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) (x - y) = ψ x - ψ y by simp; abel]
    push_cast
    rcases lt_or_ge ‖x - y‖ (ρ / 4) with l | l
    · have b := interior_subset hy
      exact (convex_ball y (ρ / 4)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (fun v hvImpl => (h v (b hvImpl)).1.differentiableAt)
        (fun v hvImpl => ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (h v (b hvImpl)).2.2) (mem_ball_self (by positivity))
        (mem_ball_iff_norm.2 l)
    · linarith [norm_sub_le (ψ x) (ψ y), (h x (matrixInProof_54 x hx)).2.1, (h y (matrixInProof_54 y hy)).2.1]
  have n1 : ‖((ContinuousLinearEquiv.refl ℂ E).symm : E →L[ℂ] E)‖₊ = 1 := ContinuousLinearMap.nnnorm_id
  have hc : Subsingleton E ∨ (1 / 2 : NNReal) < ‖((ContinuousLinearEquiv.refl ℂ E).symm : E →L[ℂ] E)‖₊⁻¹ :=
    .inr (by rw [n1]; norm_num)
  let e := ap.toOpenPartialHomeomorph _ _ hc isOpen_interior
  refine ⟨e.symm, fun σ hσ => ?_⟩
  have b1Impl : closedBall σ (ρ / 4) ⊆ s := (closedBall_subset_ball (show ρ / 4 < ρ / 2 by linarith)).trans
    (interior_maximal (fun v hvImpl u hu => hσ (by
      rw [mem_ball] at hvImpl hu
      exact mem_closedBall.2 (by linarith [dist_triangle u v σ]))) isOpen_ball)
  have finrankEqProd : ∀ v ∈ R, v + ψ v = σ → dist v σ ≤ ρ / 16 := fun v hvImpl e => by
    rw [← e, dist_self_add_right]; exact (h v hvImpl).2.1
  have t1 : σ ∈ e.target := ap.closedBall_subset_target hc isOpen_interior (by positivity) b1Impl (by
    rw [n1, mem_closedBall, dist_self_add_right]
    push_cast
    linarith [(h σ (hσ (mem_closedBall_self ackBound_4.le))).2.1])
  have t2 := matrixInProof_54 _ (e.map_target t1)
  have t3Impl : e.symm σ + ψ (e.symm σ) = σ := e.right_inv t1
  obtain ⟨a1, -, a3⟩ := h _ t2
  refine ⟨?_, mem_closedBall.2 ((finrankEqProd _ t2 t3Impl).trans (by linarith)), t3Impl, fun v hvImpl ev => ?_⟩
  · let A : E →L[ℂ] E := ContinuousLinearMap.id ℂ E + fderiv ℂ ψ (e.symm σ)
    exact e.analyticAt_symm (i := (LinearEquiv.ofInjectiveEndo (A : E →ₗ[ℂ] E) fun x y => xEqY_49 a3).toContinuousLinearEquiv)
      t1 (analyticAt_id.add a1) (((hasFDerivAt_id _).add a1.differentiableAt.hasFDerivAt).fderiv.trans (by ext; rfl))
  · exact (congrArg e.symm ev).symm.trans (e.left_inv (b1Impl (mem_closedBall.2 ((finrankEqProd v hvImpl ev).trans (by linarith)))))

end SiegelOptimalBounds.DeprecatedContDiffTheory
