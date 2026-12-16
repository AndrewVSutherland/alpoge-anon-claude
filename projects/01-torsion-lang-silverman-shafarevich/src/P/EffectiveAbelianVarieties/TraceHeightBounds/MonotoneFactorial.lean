import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.AbelianVariety3
import P.EffectiveAbelianVarieties.TraceHeightBounds.NameLevel
import P.EffectiveAbelianVarieties.TraceHeightBounds.FactorialComputableCondition

namespace ExplicitAbelianVarieties.ClosedImpl

def ValuationCondition (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def atSum (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

open AckCondition in
def ValuationConditionRangeSumCondition : Prop := ∀ G, ValuationCondition G →
  (∀ g d k, rangeSum G (atSum G) (g, d, k) ≤ jump^[2] G (g + d + k)) ∧
  (∀ g d, torsionBoundImpl G (atSum G) g d ≤ jump^[2] G (g + d)) ∧
  (∀ b n, let S := towerConstFactorial b n (factorialRange G (atSum G) b)
    (factorialInProof_12 b S).factorial + factorialInProof_59 b n S + factorialInProof_22 b n S +
      AbelianVarietyEncoding.factorialRange_3 G (atSum G) b n ≤ jump^[2] G (b + n)) ∧
  (∀ g k N n, factorialRange_5 G (atSum G) g k N n ≤ jump^[2] G (g + k + N + n)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ k n, e k n ≤ G (k + n)) → (∀ k n, C k n ≤ G (k + n)) →
    ∀ g N d, sumRangeBound e C g N d ≤ jump^[2] G (g + N + d)

end ExplicitAbelianVarieties.ClosedImpl
