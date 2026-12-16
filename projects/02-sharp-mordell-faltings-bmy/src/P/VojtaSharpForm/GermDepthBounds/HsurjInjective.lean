import P.VojtaSharpForm.GermDepthBounds.SizeDepthCondition

noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
theorem hsurjInjective : CharZeroGermCondition_9 := by
  intro updateInProof_19 F₀ F _ _ _ _ 𝒢 𝒢' ε X L hsurj hX
  have htargetInProof_2 : 𝒢'.LeadInlCarrier X L 𝒢'.D := ((updateInProof_19 F 𝒢' 0 X L).2.1 hX).1
  have hinj : Function.Injective (Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e) := by
    rintro (a | a) (b | b) h
    · exact a.elim0
    · exact a.elim0
    · exact b.elim0
    · exact congrArg Sum.inr (ε.e.injective h)
  have hfunImpl : (Sum.elim (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)) =
      𝒢'.D ∘ Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e := by
    funext a
    rcases a with a | a
    · exact a.elim0
    · rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hfunImpl]
    exact htargetInProof_2.1.comp _ hinj
  · rintro (a | a) i
    · exact a.elim0
    · exact htargetInProof_2.2 (ε.e a) i
  · have h := Fintype.card_of_bijective (⟨ε.e.injective, hsurj⟩ : Function.Bijective ε.e)
    simpa using h

end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
