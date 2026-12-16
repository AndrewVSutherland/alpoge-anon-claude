import P.SiegelModularVarieties.AnalyticGerms.Count
import P.SiegelModularVarieties.AnalyticGerms.OnePosMvPolynomial
import P.SiegelModularVarieties.UniformizingMaps.SymFromRows

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.C
open SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition SiegelModularVarieties.CountImpl SiegelModularVarieties.CountImpl.IsAlgebraicSubringCondition Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem mvPolynomialNeMetric {N J : Type} {φ : N → submoduleInProof_9 g → ℂ} {cf : J → countInProof_3 g → submoduleInProof_9 g → ℂ} {Q : (countInProof_3 g → ℂ) → Pt g → Prop}
    (hQ : ∀ d z, (∀ n, φ n z = 0) ∧ (∀ l, ∑ a, d a * cf l a z = 0) → Q d (sym z)) {v : countInProof_3 g → ℤ} {p : submoduleInProof_9 g}
    (hp : submoduleInProof_11 g ∈ 𝓝 p) (h : subalgebraInProof_8 φ cf (fun a => v a) p) : ValuationAlgebraMapNatTraceDualData Q v (sym p) := by
  obtain ⟨d, ζ, h1, h2, h3, h4, h5, h6Impl, h7⟩ := h
  choose H hH0 hH using h7
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h2.eventually_analyticAt.and
    (h1.eventually_analyticAt.and (h6Impl.and ((eventually_all.2 fun e => eventually_all.2 fun e' => hH e e').and
      (h2.continuousAt.eventually_mem (h3.symm ▸ hp))))))
  have hm : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) r := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr ht
  have hl : ∀ t : ℂ, DifferentiableAt ℂ (fun t : ℂ => (r : ℂ) * t) t := fun t => by fun_prop
  refine ⟨fun t => sym (ζ (r * t)), fun t => d (r * t), fun a b t ht => ?_, fun e t ht => ?_,
    by simp [h3], by simp [h4], ?_, fun e e' => ⟨H e e', hH0 e e', fun t ht =>
      (hb _ (hm t ht)).2.2.2.1 e e'⟩, fun t ht => ⟨(hb _ (hm t ht)).2.2.2.2.1, (hb _ (hm t ht)).2.2.2.2.2,
      hQ _ _ (hb _ (hm t ht)).2.2.1⟩⟩
  · exact ((analyticAtGtSym (hb _ (hm t ht)).1 a b).differentiableAt.comp t (hl t)).differentiableWithinAt
  · exact ((analyticAt_pi_iff.1 (hb _ (hm t ht)).2.1 e).differentiableAt.comp t (hl t)).differentiableWithinAt
  · by_contra hcon
    apply h5
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    by_contra hNeInProof
    refine hcon ⟨s / r, ?_, fun e => hNeInProof ?_⟩
    · rw [mem_ball_zero_iff] at hs ⊢
      rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    · have := vEqW e
      rwa [mul_zero, h3, mul_div_cancel₀ _ hr0] at this

end SiegelOptimalBounds.C
