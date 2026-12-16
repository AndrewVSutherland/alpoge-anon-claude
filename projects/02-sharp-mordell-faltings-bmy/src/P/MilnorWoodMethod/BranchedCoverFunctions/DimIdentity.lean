import P.MilnorWoodMethod.BranchedCoverFunctions.EqOnIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.RemContinuousWithinAtTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : SpaceMvPolynomialIsCoveringMapOnData X n} {J f : X → ℂ} {φ : X → ℝ}

omit [TopologicalSpace X] in
private theorem xMemB {A B : Set X} {x : X} (hx : x ∈ A \ (A \ B)) : x ∈ B := by
  by_contra hB
  exact hx.2 ⟨hx.1, hB⟩

private theorem continuousOnGtENNReal_2 {A : Set X} (hφ : ContinuousOn φ A) :
    ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) A :=
  ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.neg)

private theorem DenseClosureNullContinuousWithinAt.eNNRealIdentity_23 (sh : FderivMvPolynomialCondition) (h : DenseClosureNullContinuousWithinAt Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : Z.OpensDifferentiableAtToMulData f) : Z.eNNRealLeMetric (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      Y.eNNRealLeMetric fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
  have hc : ContinuousOn f Z.Ω := (sh n X Z h.right).2.2.2.2.2.1 f hf
  have hg : ContinuousOn (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) Z.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn hc.enorm).ennreal_mul (continuousOnGtENNReal_2 (hφ.mono h.valuationCondition_3))
      (fun _ _ => Or.inr ENNReal.ofReal_ne_top) fun _ _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  rw [h.matrixEqRange _ hg]
  refine ordIdentity fun x _ => ?_
  simp only [enorm_mul, mul_pow]
  ring

theorem DenseClosureNullContinuousWithinAt.mulIdentity_684 (sh : FderivMvPolynomialCondition) (rem : SpaceIsOpenCondition_6) (h : DenseClosureNullContinuousWithinAt Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.countableLeIntermediateField φ) : ∃ g ∈ Y.countableLeIntermediateField φ, ∀ x ∈ Z.Ω, g x = f x * J x := by
  have hm : Y.eNNRealLeMetric (fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) < ⊤ := by
    rw [← h.eNNRealIdentity_23 sh hφ hf.1]
    exact hf.2.2
  obtain ⟨g, hg, hg₀, he⟩ := h.eqOnIdentity_2 sh rem (hfMulApply hf.1 h.continuousWithinAtInter) hφ hm
  refine ⟨g, ⟨hg, hg₀, lt_of_eq_of_lt (lintegralCongrAeFilterUpwardsEq h.null fun x hx => ?_) hm⟩, he⟩
  rw [he (xMemB hx)]

theorem DenseClosureNullContinuousWithinAt.indicatorMembership (sh : FderivMvPolynomialCondition) (h : DenseClosureNullContinuousWithinAt Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Y.countableLeIntermediateField φ) : f * Z.Ω.indicator J⁻¹ ∈ Z.countableLeIntermediateField φ := by
  have differentiableAtGtTop : Z.OpensDifferentiableAtToMulData (f * Z.Ω.indicator J⁻¹) :=
    arithmeticOrder_3 (hfMulApply (h.differentiableAtGtTop hf.1) (arithmeticGt_2 h.continuousWithinAtInter h.matrixNeZero_8)) fun x hx => by
      simp [indicator_of_mem hx]
  refine ⟨differentiableAtGtTop, fun x hx => by simp [indicator_of_notMem hx], ?_⟩
  rw [h.eNNRealIdentity_23 sh hφ differentiableAtGtTop]
  refine lt_of_eq_of_lt (lintegralCongrAeFilterUpwardsEq h.null fun x hx => ?_) hf.2.2
  have hxZImpl := xMemB hx
  simp [indicator_of_mem hxZImpl, h.matrixNeZero_8 x hxZImpl]

theorem DenseClosureNullContinuousWithinAt.dimIdentity_25 (sh : FderivMvPolynomialCondition) (measureInProof_2 : TopologicalSpaceT2SpaceCondition) (rem : SpaceIsOpenCondition_6) (h : DenseClosureNullContinuousWithinAt Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.countableLeIntermediateField φ) = dim (Y.countableLeIntermediateField φ) := by
  refine dimIdentity_11 (Z.Ω.indicator J⁻¹) ((measureInProof_2 n X Y h.left).2.1 _ (continuousOnGtENNReal_2 hφ)) ?_ ?_
  · refine Subset.antisymm ?_ fun f hf => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact h.indicatorMembership sh hφ hg
    · obtain ⟨g, hg, he⟩ := h.mulIdentity_684 sh rem hφ hf
      refine ⟨g, hg, funext fun x => ?_⟩
      by_cases hx : x ∈ Z.Ω
      · simp [indicator_of_mem hx, he x hx, h.matrixNeZero_8 x hx]
      · simp [indicator_of_notMem hx, hf.2.1 x hx]
  · refine fun g hg h₀ => h.aEqZero sh hg.1 hg.2.1 fun x hx => ?_
    simpa [indicator_of_mem hx, h.matrixNeZero_8 x hx] using congrFun h₀ x

end Arithmetic.MilnorWood.BranchedCoverAnalysis.RemContinuousWithinAtTheory
