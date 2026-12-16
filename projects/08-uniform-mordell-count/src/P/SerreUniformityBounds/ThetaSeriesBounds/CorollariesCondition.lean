module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.ArithmeticConditionCondition

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane

def PrimeModularGroupCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ), corollariesInProof_4 ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im →
      (∀ c : ZMod 48, 0 < ∑ x : ZMod p, ‖zModExp_2 c τ x‖ ^ 2) ∧
      ∀ c c' : ZMod 48, c ≠ c' →
        ‖∑ x : ZMod p, zModExp_2 c τ x * (starRingEnd ℂ) (zModExp_2 c' τ x)‖ ≤
          (p : ℝ)⁻¹ * √(∑ x : ZMod p, ‖zModExp_2 c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖zModExp_2 c' τ x‖ ^ 2)

def PrimeZModCondition_21 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (a : ZMod p), corollariesInProof_4 ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → a ≠ 1 → a ≠ -1 → (∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) →
      ∀ c c' : ZMod 48, c ≠ 0 →
        ∑ x : ZMod p, ‖zModExp_2 c τ (a * x)‖ * ‖zModExp_2 c' τ x‖ ≤
          (log p)⁻¹ * √(∑ x : ZMod p, ‖zModExp_2 c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖zModExp_2 c' τ x‖ ^ 2)

def CorollariesCondition_516 : Prop :=
  PrimeZModCondition_8 → PrimeModularGroupCondition → PrimeZModCondition_21 → PrimeZModCondition_24

end Corollaries
