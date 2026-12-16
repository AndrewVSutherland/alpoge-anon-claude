module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition3

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3

theorem corollariesInProof_241 (h₁ : IntermediateFieldAlgebraicCondition_4) (h₂ : NumberFieldMvPolynomialCondition_92)
    (h₃ : NumberFieldInfinitePlaceCondition_16) (h₄ : CorollariesCondition_146) (h₅ : CorollariesCondition_143)
    (h₆ : CorollariesCondition_273) (h₇ : CorollariesCondition_181) (h₈ : CorollariesCondition_37)
    (h₉ : CorollariesCondition_184) (h₁₀ : CorollariesCondition_177) : CorollariesCondition_154 := by
  intro pointInProof_17 hSP hSSup adicAbvInProof hPowEqPowLePowRight_78
  have hW := h₅ pointInProof_17
  exact h₁₀ h₁ h₂ h₃ (h₇ (h₆ hW) (h₄ adicAbvInProof) hPowEqPowLePowRight_78) (h₉ hSP hSSup hPowEqPowLePowRight_78 hW (h₈ pointInProof_17))

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3
