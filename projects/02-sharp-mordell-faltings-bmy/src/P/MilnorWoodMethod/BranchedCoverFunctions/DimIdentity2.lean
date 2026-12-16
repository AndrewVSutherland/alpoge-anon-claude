import P.MilnorWoodMethod.BranchedCoverFunctions.EqOnIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.RemContinuousWithinAtTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : SpaceMvPolynomialIsCoveringMapOnData X n} {J f : X → ℂ} {φ : X → ℝ}

theorem DenseClosureNullContinuousWithinAt.existsEqOn (sh : FderivMvPolynomialCondition) (rem : SpaceIsOpenCondition_6) (h : DenseClosureNullContinuousWithinAt Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.isBoundedAtImInftyGtModularForm φ) : ∃ g ∈ Y.isBoundedAtImInftyGtModularForm φ, EqOn g f Z.Ω := by
  obtain ⟨hf₁, -, C, hC⟩ := hf
  obtain ⟨G, hG, hG₀, hGf⟩ := h.eqOnIdentity sh rem hf₁ hφ hC
  refine ⟨G, ⟨hG, hG₀, C, fun x hx => ?_⟩, hGf⟩
  have c₁ : ContinuousOn (fun y => ‖G y‖ ^ 2) Y.Ω := ((sh n X Y h.left).2.2.2.2.2.1 G hG).norm.pow 2
  have c₂ : ContinuousOn (fun y => C * Real.exp (φ y)) Y.Ω := continuousOn_const.mul hφ.rexp
  exact ContinuousWithinAt.closure_le (h.dense hx) ((c₁ x hx).mono h.valuationCondition_3) ((c₂ x hx).mono h.valuationCondition_3)
    fun y hy => by rw [hGf hy]; exact hC y hy

theorem DenseClosureNullContinuousWithinAt.dimIdentity_15 (sh : FderivMvPolynomialCondition) (measureInProof_2 : TopologicalSpaceT2SpaceCondition) (rem : SpaceIsOpenCondition_6) (h : DenseClosureNullContinuousWithinAt Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.isBoundedAtImInftyGtModularForm φ) = dim (Y.isBoundedAtImInftyGtModularForm φ) := by
  have on : ∀ g : X → ℂ, EqOn g (g * Z.Ω.indicator 1) Z.Ω := fun g x hx => by simp [hx]
  have off : ∀ g : X → ℂ, ∀ x ∉ Z.Ω, (g * Z.Ω.indicator 1 : X → ℂ) x = 0 := fun g x hx => by simp [hx]
  refine dimIdentity_11 (Z.Ω.indicator 1) ((measureInProof_2 n X Y h.left).2.2.1 φ) (Subset.antisymm ?_ fun f hf => ?_) ?_
  · rintro _ ⟨g, ⟨hg, -, C, hC⟩, rfl⟩
    exact ⟨arithmeticOrder_3 (h.differentiableAtGtTop hg) (on g), off g, C, fun x hx => by simpa [hx] using hC x (h.valuationCondition_3 hx)⟩
  · obtain ⟨g, hg, e⟩ := h.existsEqOn sh rem hφ hf
    refine ⟨g, hg, funext fun x => ?_⟩
    by_cases hx : x ∈ Z.Ω
    · exact (on g hx).symm.trans (e hx)
    · exact (off g x hx).trans (hf.2.1 x hx).symm
  · exact fun g hg e => h.aEqZero sh hg.1 hg.2.1 fun x hx => (on g hx).trans (congrFun e x)

end Arithmetic.MilnorWood.BranchedCoverAnalysis.RemContinuousWithinAtTheory
