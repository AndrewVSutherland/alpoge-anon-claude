import P.MilnorWoodMethod.RemovableSingularities.Algebraic

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

section Length
variable {ι : Type} [Fintype ι]

theorem valueNonneg_9 (v : ι → ℂ) : 0 ≤ detIdentity v := Finset.sum_nonneg fun _ _ => by positivity

theorem oneLeDetIdentity (v : ι → ℂ) : 1 ≤ 1 + detIdentity v := le_add_of_nonneg_right (valueNonneg_9 v)

theorem detIdentityPos (v : ι → ℂ) : 0 < 1 + detIdentity v := one_pos.trans_le (oneLeDetIdentity v)

theorem continuousDetIdentity : Continuous (detIdentity : (ι → ℂ) → ℝ) := by
  unfold Hyperbolic.detIdentity
  fun_prop

theorem detIdentityIff (v : ι → ℂ) : detIdentity v = 0 ↔ v = 0 := by
  unfold Hyperbolic.detIdentity
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity]
  simp [funext_iff]

theorem normLeDetIdentity_6 (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ detIdentity v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem normLeDetIdentity (v : ι → ℂ) : ‖v‖ ^ 2 ≤ detIdentity v := by
  rw [← Real.le_sqrt (norm_nonneg _) (valueNonneg_9 v), pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun i => (Real.le_sqrt (norm_nonneg _) (valueNonneg_9 v)).2 (normLeDetIdentity_6 v i)

theorem detIdentityLeCard_2 (v : ι → ℂ) : detIdentity v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  have h : ∀ i ∈ Finset.univ, ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := fun i _ => by
    gcongr
    exact norm_le_pi_norm v i
  simpa [Hyperbolic.detIdentity] using Finset.sum_le_card_nsmul _ _ _ h

theorem normIdentity_3 (c : ℂ) (v : ι → ℂ) : detIdentity (c • v) = ‖c‖ ^ 2 * detIdentity v := by
  simp [Hyperbolic.detIdentity, mul_pow, Finset.mul_sum]

theorem addBound_101 (v w : ι → ℂ) : detIdentity (v + w) ≤ 2 * detIdentity v + 2 * detIdentity w := by
  simp only [Hyperbolic.detIdentity, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖(v + w) i‖ ^ 2 ≤ (‖v i‖ + ‖w i‖) ^ 2 := by
    gcongr
    exact norm_add_le _ _
  nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]

theorem detIdentityLeCard_4 {v w : ι → ℂ} (h : ‖w - v‖ ≤ 1) :
    1 + detIdentity w ≤ (2 * Fintype.card ι + 2) * (1 + detIdentity v) := by
  have h1 := addBound_101 v (w - v)
  have h2 := detIdentityLeCard_2 (w - v)
  have h3 : ‖w - v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  have h4 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [add_sub_cancel] at h1
  nlinarith [valueNonneg_9 v, mul_nonneg h4 (valueNonneg_9 v), mul_le_mul_of_nonneg_left h3 h4]

end Length

variable {n : ℕ}

theorem differentiableGtMvPolynomial (Q : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : Space n => MvPolynomial.eval ξ Q := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

theorem isOpenDistinct (Q : MvPolynomial (Fin n) ℂ) : IsOpen {ξ : Space n | MvPolynomial.eval ξ Q ≠ 0} :=
  isOpen_ne_fun (differentiableGtMvPolynomial Q).continuous continuous_const

theorem evalNeZero {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) : ∃ ξ : Space n, MvPolynomial.eval ξ Q ≠ 0 := by
  by_contra! h
  exact hQ (MvPolynomial.funext fun ξ => by simpa using h ξ)

theorem denseDistinct {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    Dense {ξ : Space n | MvPolynomial.eval ξ Q ≠ 0} := by
  obtain ⟨mvPolynomialInProof_1018, h₀⟩ := evalNeZero hQ
  have ha : AnalyticOnNhd ℂ (fun ξ : Space n => MvPolynomial.eval ξ Q) univ := AnalyticOnNhd.eval_mvPolynomial Q
  intro ξ
  rw [mem_closure_iff_frequently]
  intro h
  exact h₀ (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ξ)
    (h.mono fun ζ hζ => by simpa using hζ) (mem_univ mvPolynomialInProof_1018))

private theorem spaceLeDetIdentity_2 (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : Space n, ‖MvPolynomial.eval ξ Q‖ ≤ C * √(1 + detIdentity ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖ + 1, by positivity, fun ξ => ?_⟩
  have h1 : 1 ≤ √(1 + detIdentity ξ) := Real.one_le_sqrt.2 (oneLeDetIdentity ξ)
  have h2 : ∀ i, ‖ξ i‖ ≤ √(1 + detIdentity ξ) := fun i =>
    Real.le_sqrt_of_sq_le (by linarith [normLeDetIdentity_6 ξ i])
  calc ‖MvPolynomial.eval ξ Q‖ ≤ ∑ d ∈ Q.support, ‖Q.coeff d‖ * √(1 + detIdentity ξ) ^ Q.totalDegree := by
        rw [MvPolynomial.eval_eq]
        refine norm_sum_le_of_le _ fun d hd => ?_
        rw [norm_mul, norm_prod]
        gcongr
        calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, √(1 + detIdentity ξ) ^ d i := by
              simp only [norm_pow]
              gcongr with i
              exact h2 i
          _ ≤ _ := by
              rw [Finset.prod_pow_eq_pow_sum]
              exact pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        gcongr
        linarith

theorem spaceLeDetIdentity (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : Space n, ‖MvPolynomial.eval ξ Q‖ ≤ C * (1 + detIdentity ξ) ^ Q.totalDegree := by
  obtain ⟨C, hC, h⟩ := spaceLeDetIdentity_2 Q
  refine ⟨C, hC, fun ξ => (h ξ).trans ?_⟩
  gcongr
  exact Real.sqrt_le_self_iff.2 (Or.inr (oneLeDetIdentity ξ))

theorem ballEqO {O : Set (Space n)} (hO : IsOpen O) :
    ∃ (c : ℕ → Space n) (r : ℕ → ℝ), ⋃ k, ball (c k) (r k) = O := by
  obtain ⟨T, hT, hU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : {z : Space n × ℝ // ball z.1 z.2 ⊆ O} => ball z.1.1 z.1.2) fun _ => isOpen_ball
  let z₀ : {z : Space n × ℝ // ball z.1 z.2 ⊆ O} := ⟨(0, 0), by simp⟩
  obtain ⟨e, he⟩ := (hT.insert z₀).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun k => (e k).1.1, fun k => (e k).1.2, subset_antisymm (iUnion_subset fun k => (e k).2) fun ξ hξ => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO ξ hξ
  have hm : ξ ∈ ⋃ z ∈ T, ball z.1.1 z.1.2 := hU ▸ mem_iUnion.2 ⟨⟨(ξ, r), hb⟩, mem_ball_self hr⟩
  obtain ⟨z, hz, hFromSpecIdentity_2⟩ := mem_iUnion₂.1 hm
  obtain ⟨k, rfl⟩ : z ∈ range e := he ▸ mem_insert_of_mem _ hz
  exact mem_iUnion.2 ⟨k, hFromSpecIdentity_2⟩

theorem valueNonneg_56 {X : Type} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (x : X) : 0 ≤ U.α x := Real.log_nonneg (oneLeDetIdentity _)

theorem expEqDetIdentity {X : Type} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (m : ℕ) (x : X) :
    Real.exp (m * U.α x) = (1 + detIdentity (U.p x)) ^ m := by
  rw [Real.exp_nat_mul, SpaceMvPolynomialIsCoveringMapOnData.α, Real.exp_log (detIdentityPos _)]

end Arithmetic.MilnorWood.BranchedCoverAnalysis
