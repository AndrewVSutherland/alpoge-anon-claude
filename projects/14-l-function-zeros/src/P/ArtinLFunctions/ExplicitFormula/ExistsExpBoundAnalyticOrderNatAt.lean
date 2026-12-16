module

public import P.ArtinLFunctions.ExplicitFormula.Target
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ArtinLSeries.AnalyticOrderNatAtDivTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem existsExpBoundAnalyticOrderNatAt (D : MatrixInProof_3 sh) (k : D.idx) (t0 : ℝ) : ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ,
    ∀ δ s : ℝ, 0 < δ → δ ≤ r → |s| ≤ r →
      |D.expBound k δ (t0 + s) -
          (analyticOrderNatAt (D.fn k) (1 / 2 + t0 * I) : ℝ) * (δ / (δ ^ 2 + s ^ 2))| ≤ M := by
  set ρ : ℂ := 1 / 2 + t0 * I with hρ
  have hfaImpl : AnalyticOnNhd ℂ (D.fn k) Set.univ := fun z _ => (D.polynomialEqEval_2 k).analyticAt z
  have h2 : analyticOrderAt (D.fn k) 2 ≠ ⊤ := by
    have hRootNeValuation : D.fn k 2 ≠ 0 := D.hValueNeZero_4 k 2 (by norm_num)
    rw [((D.polynomialEqEval_2 k).analyticAt 2).analyticOrderAt_eq_zero.mpr hRootNeValuation]
    exact ENat.zero_ne_top
  have hMaximalIdealEqIdeal : analyticOrderAt (D.fn k) ρ ≠ ⊤ :=
    hfaImpl.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ _)
      (Set.mem_univ _) h2
  set m := analyticOrderNatAt (D.fn k) ρ with hm
  have hmeq : analyticOrderAt (D.fn k) ρ = m := (Nat.cast_analyticOrderNatAt hMaximalIdealEqIdeal).symm
  obtain ⟨g, hga, hgne, hfg⟩ := ((D.polynomialEqEval_2 k).analyticAt ρ).analyticOrderAt_eq_natCast.mp hmeq
  have logHeightLeFinrank : ∀ᶠ z in nhds ρ, D.fn k z = (z - ρ) ^ m • g z ∧ AnalyticAt ℂ g z ∧ g z ≠ 0 :=
    hfg.and (hga.eventually_analyticAt.and (hga.continuousAt.eventually_ne hgne))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp logHeightLeFinrank
  have hKsub : Metric.closedBall ρ (ε / 2) ⊆ Metric.ball ρ ε :=
    Metric.closedBall_subset_ball (by linarith)
  have hcont : ContinuousOn (logDeriv g) (Metric.closedBall ρ (ε / 2)) := by
    intro z hz
    have hz' := hball z (hKsub hz)
    exact ((hz'.2.1.deriv.continuousAt).div hz'.2.1.continuousAt hz'.2.2).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall ρ (ε / 2)).exists_bound_of_continuousOn hcont
  refine ⟨ε / 4, by positivity, M, fun δ s hδ hδr hs => ?_⟩
  set z : ℂ := 1 / 2 + δ + ((t0 + s : ℝ) : ℂ) * I with hz
  have hzρ : z - ρ = δ + s * I := by
    rw [hz, hρ]; push_cast; ring
  have hdist : dist z ρ ≤ ε / 2 := by
    rw [dist_eq_norm, hzρ]
    calc ‖(δ : ℂ) + s * I‖ ≤ ‖(δ : ℂ)‖ + ‖(s : ℂ) * I‖ := norm_add_le _ _
      _ = |δ| + |s| := by simp
      _ ≤ ε / 2 := by rw [abs_of_pos hδ]; linarith
  have hAdjoinMembership_2 : z ∈ Metric.closedBall ρ (ε / 2) := Metric.mem_closedBall.mpr hdist
  have hBBound_8 := hKsub hAdjoinMembership_2
  have hNeInProof : z - ρ ≠ 0 := by
    rw [hzρ]; intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hloc : D.fn k =ᶠ[nhds z] fun w => (w - ρ) ^ m * g w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hBBound_8] with w hw
    simpa [smul_eq_mul] using (hball w hw).1
  have hgzImpl := hball z hBBound_8
  have differentiableOnEqExp : logDeriv (D.fn k) z = (m : ℂ) / (z - ρ) + logDeriv g z := by
    rw [logDeriv_apply, hloc.deriv_eq, hloc.self_of_nhds, ← logDeriv_apply]
    rw [show (fun w => (w - ρ) ^ m * g w) = (fun w => (w - ρ) ^ m) * g from rfl,
      logDeriv_mul (f := fun w => (w - ρ) ^ m) z (pow_ne_zero _ hNeInProof) hgzImpl.2.2
      (by fun_prop) hgzImpl.2.1.differentiableAt]
    rw [logDeriv_fun_pow (f := fun w => w - ρ) (by fun_prop)]
    congr 1
    rw [logDeriv_apply]
    simp [deriv_sub_const]
    field_simp
  have hreImpl : ((m : ℂ) / (z - ρ)).re = (m : ℝ) * (δ / (δ ^ 2 + s ^ 2)) := by
    rw [hzρ, Complex.div_re]
    simp [Complex.normSq_apply]
    ring
  have hw : D.expBound k δ (t0 + s) = (logDeriv (D.fn k) z).re := rfl
  rw [hw, differentiableOnEqExp, Complex.add_re, hreImpl, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (hM z hAdjoinMembership_2)

end ArtinLSeries.AnalyticOrderNatAtDivTheory
