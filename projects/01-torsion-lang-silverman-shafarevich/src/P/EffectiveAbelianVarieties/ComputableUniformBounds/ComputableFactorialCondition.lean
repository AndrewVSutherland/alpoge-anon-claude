import P.EffectiveAbelianVarieties.HermiteReduction.Factorial

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Height Module

def NumberFieldMatrixCondition_5 (g N c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (a : V (Fin g)) y x w, subringMvPolynomial Ω → IdealSpanCondition i y (intermediateFieldInProof_3 N Ω) → IdealSpanCondition i x (valuationIdentity_4 N Ω a) →
    IdealSpanCondition i w (tangentImpl N Ω a) → (g + 1) * logHeight x + logHeight y ≤ logHeight w + c * finrank ℚ L

def ComputableFactorialCondition : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ g N : ℕ, 2 * factorialInProof g ≤ N → 4 ∣ N → NumberFieldMatrixCondition_5 g N (c g N)

end ExplicitAbelianVarieties
