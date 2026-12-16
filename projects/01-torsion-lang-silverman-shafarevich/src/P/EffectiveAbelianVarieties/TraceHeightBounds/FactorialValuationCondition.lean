import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableFactorialCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FoundationsLemmas2

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K NumberField Height MvPolynomial Module

structure MatrixValuationIdentityDenseLogData (g N : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → toLexInProof (Fin g) N → L
  pNeEval : subringMvPolynomial Ω
  addSubgroupInProof_4 : ∀ j, IdealSpanCondition i (y j) (valuationIdentity_4 N Ω (j • a))
  dense : ∀ (Q : MvPolynomial (toLexInProof (Fin g) N) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (valuationIdentity_4 N Ω (j • a)) Q = 0) →
    ∀ x, eval (valuationIdentity_4 N Ω x) Q = 0

def MatrixValuationIdentityDenseLogData.FilterAtTopCondition {g N : ℕ} {L : Type} [Field L] [NumberField L] (o : MatrixValuationIdentityDenseLogData g N L) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (o.y j) ≤ (η + ε) * j ^ 2

def NumberFieldFinrankCondition_179 (g N d c s : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : MatrixValuationIdentityDenseLogData g N L) (η : ℝ),
  finrank ℚ L ≤ d → o.FilterAtTopCondition η → logHeight (o.y 0) ≤ c * (η + 1 + s * Real.log |(discr L : ℝ)|)

def SpaceAnalyticOnNhdCondition (g N d c : ℕ) (P : ℤ → Prop) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : MatrixValuationIdentityDenseLogData g N L)
  (η : ℝ), finrank ℚ L ≤ d → P (discr L) → o.FilterAtTopCondition η → 1 + logHeight (o.y 0) ≤ c * η

def FactorialValuationCondition : Prop := ∀ g N d : ℕ, g ≠ 0 → 2 * factorialInProof g ≤ N → 4 ∣ N →
  (IsWeightedHomogeneousLogHeightTheory.PderivCondition → ∃ c, SpaceAnalyticOnNhdCondition g N d c fun _ => True) ∧
    (IsWeightedHomogeneousLogHeightTheory.valuationInProof → (∃ c, NumberFieldFinrankCondition_179 g N d c 1) ∧ ∀ D : ℕ, ∃ c, SpaceAnalyticOnNhdCondition g N d c (·.natAbs ≤ D))

end ExplicitAbelianVarieties
