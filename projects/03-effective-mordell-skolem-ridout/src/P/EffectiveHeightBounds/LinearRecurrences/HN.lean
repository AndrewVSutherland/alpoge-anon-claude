module
public import P.EffectiveHeightBounds.LinearRecurrences.ArithmeticRoth2
public import P.EffectiveHeightBounds.LinearRecurrences.RecurrenceStep

public section

noncomputable section
namespace Arithmetic.Roth.Subspace

theorem hNInProof (hNInProof_4 : ComputablePositivityThresholdWith) (leadInProof_7 : ComputablePositivityFiniteWith) :
    ComputableInitCondition := by
  intro hA C hCc hC
  obtain ⟨_, N', _, hN', _, hfin⟩ := hNInProof_4 hA C hCc hC
  exact leadInProof_7 N' hN' hfin

end Arithmetic.Roth.Subspace
