import P.MilnorWoodMethod.BranchedCoverFunctions.MvPolynomialEval2
import P.MilnorWoodMethod.BranchedCoverFunctions.LogLeC

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.MeromorphicAtClosedBallMemNhdsTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem differentiableOnInProof_4 (sh : FderivMvPolynomialCondition) (hC : C.MvPolynomialEvalCondition) (h : C.MvPolynomialEvalCondition_7 β e σ r) {f : X → ℂ}
    (hf : C.OpensDifferentiableAtToMulData f) (i : Fin k) : DifferentiableOn ℂ (f ∘ σ i) (arithmeticInProof_5 (e i) r) := by
  intro s₀ hs₀
  obtain ⟨-, -, hσ, hmem⟩ := h.2.2.1 i
  have hD := (AddSubgroupRealCondition.isOpenInProof_5 (e i) r).mem_nhds hs₀
  obtain ⟨ρ, hρ, τ, hτ, hInlEqBy⟩ := ballEqX sh hC (hmem s₀ hs₀).1
  have logHeightLeFinrank := (sh 1 X C hC).2.2.2.1 _ τ hτ _ (mem_ball_self hρ)
  rw [hInlEqBy] at logHeightLeFinrank
  have ht : Tendsto (σ i) (𝓝 s₀) (𝓝[C.Ω] (σ i s₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hσ.continuousAt hD, mem_of_superset hD fun s hs => (hmem s hs).1⟩
  have heq : f ∘ σ i =ᶠ[𝓝 s₀] (f ∘ τ) ∘ fun s (_ : Fin 1) => elimInProof_11 (β i) (e i) s := by
    filter_upwards [ht.eventually logHeightLeFinrank, hD] with s hs boundedDegree_140
    simp only [Function.comp_apply]
    rw [← AddSubgroupRealCondition.sIdentityGt h i boundedDegree_140, hs]
  have valuationInProof_91 : DifferentiableAt ℂ (f ∘ τ) fun _ => elimInProof_11 (β i) (e i) s₀ := by
    rw [← AddSubgroupRealCondition.sIdentityGt h i hs₀]
    exact (hf _ τ hτ).differentiableAt (ball_mem_nhds _ hρ)
  have hp : DifferentiableAt ℂ (fun s (_ : Fin 1) => elimInProof_11 (β i) (e i) s) s₀ :=
    differentiableAt_pi.2 fun _ => AddSubgroupRealCondition.differentiableAtInProof_5 _ _ hs₀.1
  exact ((valuationInProof_91.comp s₀ hp).congr_of_eventuallyEq heq).differentiableWithinAt

theorem elimLeC (b : Option ℂ) (e : ℕ) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ (2 * e) * (1 + ‖elimInProof_11 b e s‖ ^ 2) ≤ c := by
  have h₁ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (closedBall_mem_nhds 0 one_pos) fun s hs => by simpa using hs)
  cases b with
  | none =>
    refine ⟨2, ?_⟩
    filter_upwards [h₁, self_mem_nhdsWithin] with s hs hs₀
    have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs₀
    have hp : ‖s‖ ^ (2 * e) ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
    have : ‖s‖ ^ (2 * e) * ‖elimInProof_11 none e s‖ ^ 2 = 1 := by
      simp only [elimInProof_11, Option.elim, norm_inv, norm_pow]
      rw [mul_comm 2 e, pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hn), one_pow]
    linarith
  | some b =>
    refine ⟨1 * (1 + (‖b‖ + 1) ^ 2), ?_⟩
    filter_upwards [h₁] with s hs
    have : ‖elimInProof_11 (some b) e s‖ ≤ ‖b‖ + 1 := by
      refine (norm_add_le b (s ^ e)).trans ?_
      rw [norm_pow]
      gcongr
      exact pow_le_one₀ (norm_nonneg _) hs
    gcongr
    exact pow_le_one₀ (norm_nonneg _) hs

theorem meromorphicAtInProof (sh : FderivMvPolynomialCondition) (hC : C.MvPolynomialEvalCondition) (h : C.MvPolynomialEvalCondition_7 β e σ r) {f : X → ℂ}
    (hf : C.MvPolynomialEvalCondition_3 f) (i : Fin k) : MeromorphicAt (f ∘ σ i) 0 := by
  obtain ⟨he, -, -, hmem⟩ := h.2.2.1 i
  have hD := AddSubgroupRealCondition.isOpenLtFunPropMem he h.1
  obtain ⟨a, K, hK, hb⟩ := (mvPolynomialGt_8 hf).exists
  obtain ⟨c, hc⟩ := elimLeC (β i) (e i)
  set D : ℂ → ℂ := fun s => MvPolynomial.eval (fun _ => elimInProof_11 (β i) (e i) s) C.Δ with denInProof_12
  have hMaxBound_2 : MeromorphicAt D 0 := AddSubgroupRealCondition.meromorphicAtGtMvPolynomial _ _ _
  have hg : MeromorphicAt (fun s => D s ^ a * f (σ i s)) 0 := by
    refine meromorphicAtInProof_3 (N := 2 * e i * (a * (C.Δ.totalDegree + 1)))
      (c := K * c ^ (a * (C.Δ.totalDegree + 1))) ?_ ?_
    · filter_upwards [hD] with s hs
      refine DifferentiableAt.mul (DifferentiableAt.pow ?_ a)
        ((differentiableOnInProof_4 sh hC h hf.1 i).differentiableAt ((AddSubgroupRealCondition.isOpenInProof_5 _ _).mem_nhds hs))
      exact ((differentiableGtMvPolynomial C.Δ) _).comp s
        (differentiableAt_pi.2 fun _ => AddSubgroupRealCondition.differentiableAtInProof_5 _ _ hs.1)
    · filter_upwards [hD, hc] with s hs hcs
      have hx := hb _ (hmem s hs).1
      rw [AddSubgroupRealCondition.detIdentityEqToLp, AddSubgroupRealCondition.sIdentityGt h i hs] at hx
      calc _ ≤ ‖s‖ ^ (2 * e i * (a * (C.Δ.totalDegree + 1))) *
            (K * (1 + ‖elimInProof_11 (β i) (e i) s‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by
            rw [norm_mul, norm_pow]; gcongr
        _ = K * (‖s‖ ^ (2 * e i) * (1 + ‖elimInProof_11 (β i) (e i) s‖ ^ 2)) ^ (a * (C.Δ.totalDegree + 1)) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ _ := by gcongr
  refine (hg.div (hMaxBound_2.pow a)).congr ?_
  filter_upwards [hD] with s hs
  have hNeInProof : D s ≠ 0 := by
    have := hC.2.1 _ (hmem s hs).1
    rwa [AddSubgroupRealCondition.sIdentityGt h i hs] at this
  simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hNeInProof)

end Arithmetic.MilnorWood.BranchedCoverAnalysis.MeromorphicAtClosedBallMemNhdsTheory
