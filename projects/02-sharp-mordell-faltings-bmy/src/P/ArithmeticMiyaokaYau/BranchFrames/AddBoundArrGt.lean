import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem addBoundArrGt : DualCondition_3 := by
  intro tendstoGtCoeff sp addBound_2 ta aMemIntermediateField arrGt I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D n' p A hD hn htan hmem
  refine tendstoGtCoeff.transfer I U K φ κ a hφ halg A _ ((addBound_2 K A).2 S D.ackBound hmem).2 fun L Ω _ _ _ t hB i => ?_
  have := hB.closed
  obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
  obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
  obtain ⟨σ, hσ⟩ := sp.maximalIdealEqLog _ _ K F Ω _ _ _ hl
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((arrGt _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
    ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
  have h4 := aMemIntermediateField S Ω F' _ h1 L t n' p hB hn (h3.mpr htan)
  rw [h2] at h4
  exact h4 ((tendstoGtCoeff.meanInProof K L Ω t hB i).1 A _ ((addBound_2 K A).2 S D.ackBound hmem).1)

end Arithmetic.Parshin.DataImpl
