module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.NumberFieldSubalgebraCondition_6

open NumberField Module

def ArithmeticAbelianHeightsCondition_340 {K : Type} [Field K] (B O : Set K) : Prop :=
  ∀ y ∈ O, ∃ b ∈ B, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ O ∧ y = b * s⁻¹

def NumberFieldSubalgebraCondition_15 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (B : Subalgebra (𝓞 L) K), finrank K Ω[K⁄L] = g → IsLocalRingIsFractionRingCondition L B →
    ∃ t : Fin g → K, (∀ i, t i ∈ B) ∧ ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧
      KaehlerDifferential.D L K b = ∑ i, c i • KaehlerDifferential.D L K (t i)

def NumberFieldSubalgebraCondition_17 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (B O : Subalgebra (𝓞 L) K), IsLocalRingIsFractionRingCondition L B → B ≤ O → ArithmeticAbelianHeightsCondition_340 (B : Set K) O →
    Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def NumberFieldSubalgebraCondition_12 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (B : Subalgebra (𝓞 L) K), IsLocalRingIsFractionRingCondition L B → IsNoetherianRing B ∧ IsIntegrallyClosed B

def SubringIsNoetherianRingCondition : Prop := ∀ (K : Type) [Field K] (B : Subring K), IsNoetherianRing B →
  IsIntegrallyClosed B → IsFractionRing B K → ∀ x ∉ B, ∃ O : Subring K, B ≤ O ∧ (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) ∧
    ArithmeticAbelianHeightsCondition_340 (B : Set K) O ∧ x ∉ O

end Arithmetic.AbelianHeights.Neron.NumberFieldSubalgebraCondition_6
