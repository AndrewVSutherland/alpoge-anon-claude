import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule
import P.GaussianGeometryMethod.RandomIntegerVariables.Box

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.elimInr
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E

theorem unfoldLeTrans : SubmoduleCondition_30 := by
  intro σ τ _ Z Z' π h f
  unfold subalgebraMvPolynomial at h ⊢
  refine le_trans (IndexOfDiscreteTheory.measureRealMonoSubmoduleLe fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push_neg at hc
  exact hβ (congrArg (f β) (funext hc))

theorem keyMeasure : SubmoduleSizedCondition_2 := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := realBound (productUniformMeasure.map X) (measureInProof_4 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (measurableInProof hl) MeasurableSet.of_discrete,
      measureReal_def (measureInProof_4 _),
    ArithmeticAbelianHeightsCondition_6.measureEqZero_2, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem unfoldLeTrans_2 : SubmoduleCondition_29 := by
  intro σ _ Z Z' π h
  unfold subalgebraMvPolynomial at h ⊢
  refine le_trans (IndexOfDiscreteTheory.measureRealMonoSubmoduleLe fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩

theorem zUnfold : ZSubmoduleCondition := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold subalgebraMvPolynomial at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (IndexOfDiscreteTheory.measureRealMonoSubmoduleLe
      (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := productUniformMeasure) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}

theorem arithmeticElimInr_2 : NeZeroSubmoduleCondition_2 := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩

end Arithmetic.E.elimInr
