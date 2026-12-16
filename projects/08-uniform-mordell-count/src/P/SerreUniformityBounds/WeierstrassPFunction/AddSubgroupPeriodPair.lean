module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition3
public import P.SerreUniformityBounds.WeilRepresentationForms.AddSubgroup

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane

theorem addSubgroupPeriodPair : PeriodPairModularFormCondition := by
  intro τ μ L hμ h₁ h₂
  have hL : L = CorollariesCondition_18.ModelSubmoduleCondition.addSubgroupInProof_20 τ μ hμ := by
    obtain ⟨ω₁, ω₂, h⟩ := L
    simp only at h₁ h₂
    subst h₁ h₂
    simp only [CorollariesCondition_18.ModelSubmoduleCondition.addSubgroupInProof_20, PeriodPair.mk.injEq, and_true]
    ring
  subst hL
  exact ⟨CorollariesCondition_18.ModelSubmoduleCondition.addSubgroupEqModularForm_2 τ μ hμ,
    CorollariesCondition_18.ModelSubmoduleCondition.addSubgroupEqModularForm τ μ hμ⟩

end Corollaries
