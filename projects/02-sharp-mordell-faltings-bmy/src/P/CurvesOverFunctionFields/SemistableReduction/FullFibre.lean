import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem fullFibre : LocConditionCondition_2 := by
  intro hG pderivInProof_11 hZImpl hL L Ω F _ _ _ _ _ _ b S V hb hV f w hn hw hf
  have ch := pderivInProof_11 L Ω F b S V hb hV f hn.full
  rcases (hZImpl L Ω F b S V hb hV f hn.full).2 w hw hf with ⟨i, rfl⟩ | ⟨β, hβ, h⟩
  · obtain ⟨P, hP, -⟩ := (ch.fibre 0).2 i
    exact ⟨⟨i, P⟩, hP, fun h => absurd ((hG L Ω F b hb _ f).2 (ch.algebraicIndependentIdentity i)).1 h.ne, fun a ha => ha.2.1⟩
  · refine ⟨β, hβ, fun h1 => by_contra fun h2 => ?_, fun a ha => ?_⟩
    · have := w.map_sub_lt h1 (h f ch.self)
      rw [sub_sub_cancel, hw, hb.const _ h2] at this
      exact lt_irrefl _ this
    · obtain ⟨s, hs, h1, h2⟩ := hL L Ω F b S V hb hV f β hn hβ a ha
      have h3 := w.map_one_add_of_lt (h s hs)
      have h4 := (ch.val _ h2 w hw hf).1
      simp only [h1, coeffEqSupport, map_one, add_sub_cancel] at h3
      rwa [map_mul, h3, one_mul] at h4

end Arithmetic.FunctionFieldCurves.NodalReduction
