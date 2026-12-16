import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.FrequentlyZeroIffEventuallyZeroTheory_2

open Arithmetic.Hyperbolic

variable {N n : ℕ}

private lemma tMemClosedBall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∃ᶠ t in 𝓝[≠] z, t ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨w, hw, hwz⟩ : ∃ w ∈ closedBall (0 : ℂ) 1, w ≠ z := by
    by_cases h : z = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨0, by simp, Ne.symm h⟩
  let f : ℝ → ℂ := fun s => (1 - s) • z + s • w
  have hf : Continuous f := by fun_prop
  have rEqZero : f 0 = z := by simp [f]
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, f s ∈ closedBall (0 : ℂ) 1 ∧ f s ≠ z := by
    intro s hs
    refine ⟨(convex_closedBall (0 : ℂ) 1) hz hw (by linarith [hs.2]) hs.1.le (by ring), fun h => ?_⟩
    have : s • (w - z) = 0 := by
      have : f s - z = s • (w - z) := by simp only [f]; module
      rw [← this, h, sub_self]
    rcases smul_eq_zero.1 this with h1 | h1
    · exact hs.1.ne' h1
    · exact hwz (sub_eq_zero.1 h1)
  have logHeightLeFinrank : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, logHeightLeFinrank.mono fun s hs => (hmem s hs).2⟩
    rw [← rEqZero]
    exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.frequently (logHeightLeFinrank.mono fun s hs => (hmem s hs).1).frequently

private lemma spaceGt {k : ℕ} : Continuous fun B : Fin k → Space N => cardEqT B := by
  unfold cardEqT
  refine continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun x : Fin k → Space N => star (x a) ⬝ᵥ x b
  exact Continuous.dotProduct (by fun_prop) (by fun_prop)

theorem fieldGt (fderivInProof_19 : DepLamAllDepData) (C : Cone N n) {X : ℂ → Space N} {B : ℂ → Fin (n + 1) → Space N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hB : AnalyticOnNhd ℂ B (closedBall 0 1))
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, C.OrthonormalCondition (X z) (B z)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∀ᶠ t in 𝓝 z, C.OrthonormalCondition (X t) (B t) := by
  have hvan : ∀ f : ℂ → ℂ, AnalyticAt ℂ f z → (∀ t ∈ closedBall (0 : ℂ) 1, f t = 0) → ∀ᶠ t in 𝓝 z, f t = 0 :=
    fun f hf h0 => hf.frequently_zero_iff_eventually_zero.1
      ((tMemClosedBall hz).mono fun t ht => h0 t ht)
  have singleInProof_50 : ∀ i, AnalyticAt ℂ (fun t => X t i) z := analyticAt_pi_iff.1 (hX z hz)
  have hOneLePow : ∀ a l, AnalyticAt ℂ (fun t => B t a l) z := fun a =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hB z hz) a)
  have aevalEqEvalEval : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (X t) p) z := fun p => by
    simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial (A := ℂ) singleInProof_50 p
  have heq : ∀ j, ∀ᶠ t in 𝓝 z, MvPolynomial.eval (X t) (C.eqn j) = 0 := fun j =>
    hvan _ (aevalEqEvalEval _) fun t ht => (hF t ht).1.2 j
  have htan : ∀ a j, ∀ᶠ t in 𝓝 z, evalLeUniv (C.eqn j) (X t) ⬝ᵥ B t a = 0 := fun a j => by
    refine hvan _ ?_ fun t ht => (hF t ht).2.1 a j
    simp only [dotProduct, evalLeUniv]
    convert Finset.analyticAt_sum Finset.univ fun i _ => (aevalEqEvalEval (MvPolynomial.pderiv i (C.eqn j))).mul (hOneLePow a i)
      using 1
    ext t
    simp [Finset.sum_apply]
  have hNeInProof : ∀ᶠ t in 𝓝 z, X t ≠ 0 := (hX z hz).continuousAt.eventually_ne (hF z hz).1.1
  have transvectionInProof_6 : ∀ᶠ t in 𝓝 z, 0 < cardEqT (B t) :=
    continuousAt_const.eventually_lt (spaceGt.continuousAt.comp (hB z hz).continuousAt)
      (((fderivInProof_19 N (n + 1)).1 (B z)).2.1.2 (hF z hz).2.2)
  have heq' := Filter.eventually_all.2 heq
  have hAevalIdentity_33 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 (htan a)
  filter_upwards [heq', hAevalIdentity_33, hNeInProof, transvectionInProof_6] with t h1 h2 h3 h4
  exact ⟨⟨h3, h1⟩, h2, ((fderivInProof_19 N (n + 1)).1 (B t)).2.1.1 h4⟩

end Arithmetic.Hyperbolic.FrequentlyZeroIffEventuallyZeroTheory_2
