import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.elimInr
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E

def submoduleInProof_313 (g : subgroupEquiv) : MixedSampleSpace ≃ᵐ MixedSampleSpace where
  toEquiv := g.1.symm
  measurable_toFun := measurableSubmodule g⁻¹
  measurable_invFun := measurableSubmodule g

theorem submoduleReal : SubmoduleSubgroupEquivCondition_8 := by
  intro σ _ Z Z' π g _ _ h
  have hP : productUniformMeasure.map (submoduleInProof_313 g) = productUniformMeasure := measureEqInfinitePiEq g⁻¹
  have hs : {ω | ∃ α, submoduleInProof_21 g Z α ω ≠ submoduleInProof_21 g Z' α ω} =
      (submoduleInProof_313 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : productUniformMeasure.real ((submoduleInProof_313 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) =
      productUniformMeasure.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (submoduleInProof_313 g).map_apply, hP]
  unfold subalgebraMvPolynomial eventProbability at h ⊢
  rw [hs, he]
  exact h

end Arithmetic.E.elimInr
