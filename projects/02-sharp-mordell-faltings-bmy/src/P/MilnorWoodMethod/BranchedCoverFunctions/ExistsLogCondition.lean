import P.MilnorWoodMethod.BranchedCoverFunctions.MeromorphicAt

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.MeromorphicAtClosedBallMemNhdsTheory
open Hyperbolic (Space detIdentity)

section Linear
variable {X : Type} {τ : ℂ → X} {φ ψ : X → ℝ} {a b : ℝ}

theorem hcAnd_3 (hφ : LogCondition_2 τ φ a) (hψ : LogCondition_2 τ ψ b) : LogCondition_2 τ (φ + ψ) (a + b) := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨d, hd⟩ := hψ
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with s hs hs'
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add hs hs'))
  congr 1
  rw [Pi.add_apply]
  ring

theorem filterUpwardsLog (c : ℝ) (hφ : LogCondition_2 τ φ a) : LogCondition_2 τ (c • φ) (c * a) := by
  obtain ⟨d, hd⟩ := hφ
  refine ⟨|c| * d, ?_⟩
  filter_upwards [hd] with s hs
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg c)

end Linear

variable {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem existsLogCondition_3 (sh : FderivMvPolynomialCondition) (hC : C.MvPolynomialEvalCondition) (h : C.MvPolynomialEvalCondition_7 β e σ r) {B : X → ℝ}
    (hB : C.LinearIndependentCondition B) (i : Fin k) : ∃ a : ℤ, LogCondition_2 (σ i) B a := by
  obtain ⟨m, W, hW, hB⟩ := hB
  have mvPowerSeriesPderiv : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
    filter_upwards [AddSubgroupRealCondition.isOpenLtFunPropMem (h.2.2.1 i).1 h.1] with s hs using ((h.2.2.1 i).2.2.2 s hs).1
  obtain ⟨a, c, hc⟩ := logLeC_4 (g := fun j => W j ∘ σ i)
    (fun j => meromorphicAtInProof sh hC h (hW j) i) (mvPowerSeriesPderiv.mono fun s hs => (hB _ hs).1)
  refine ⟨a, c, ?_⟩
  filter_upwards [mvPowerSeriesPderiv, hc] with s hs hs'
  rwa [(hB _ hs).2]

theorem existsLogCondition (sh : FderivMvPolynomialCondition) (hC : C.MvPolynomialEvalCondition) (h : C.MvPolynomialEvalCondition_7 β e σ r) {φ : X → ℝ}
    (hφ : C.IsCoveringMapOnCondition φ) (i : Fin k) : ∃ a : ℤ, LogCondition_2 (σ i) φ a := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨a, ha⟩ := existsLogCondition_3 sh hC h hB i
  obtain ⟨a', ha'⟩ := existsLogCondition_3 sh hC h hB' i
  refine ⟨a - a', ?_⟩
  simpa [sub_eq_add_neg] using hcAnd_3 ha (filterUpwardsLog (-1) ha')

theorem existsLogCondition_2 (sh : FderivMvPolynomialCondition) (hC : C.MvPolynomialEvalCondition) (h : C.MvPolynomialEvalCondition_7 β e σ r) {φ : X → ℝ}
    (hφ : C.ContinuousOnClosedBallCondition φ) (i : Fin k) : ∃ a, LogCondition_2 (σ i) φ a := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact (existsLogCondition_3 sh hC h hB i).elim fun a ha => ⟨a, ha⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add φ ψ _ _ hφ hψ => exact hφ.elim fun a ha => hψ.elim fun b hb => ⟨_, hcAnd_3 ha hb⟩
  | smul c φ _ hφ => exact hφ.elim fun a ha => ⟨_, filterUpwardsLog c ha⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis.MeromorphicAtClosedBallMemNhdsTheory
