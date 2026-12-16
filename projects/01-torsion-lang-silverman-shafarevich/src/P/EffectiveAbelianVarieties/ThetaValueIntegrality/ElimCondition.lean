import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.SpaceNeZero

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory

theorem elimCondition_3 {β : ℕ → ℕ} (frames : NumberFieldZModCarrierCondition) (h : ComputableComplexCondition_2 β) : ElimCondition_2 β := by
  refine h.imp fun H h => ⟨h.1, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨χ, hχ⟩ := (frames K).1
  obtain ⟨E, hE, inv⟩ := h.2 n K A e g F a b c d χ hχ
  exact F.spaceNeZero hχ hE (Nat.factorial_ne_zero _) inv

end ExplicitAbelianVarieties
