module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition

@[expose] public section

namespace Corollaries

open Polynomial PowerFreeValues

def CastRingHomSeparableCondition_81 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
      c * N ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
        ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def CorollariesCondition_655 : Prop := CastRingHomSeparableCondition_7 → CastRingHomSeparableCondition_81

open scoped Classical in
def CastRingHomSeparableCondition_76 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * N ≤ ((Finset.Icc 1 N).filter fun n : ℕ => IsPowerFree 2 (f.eval (n : ℤ))).card

def CorollariesCondition_592 : Prop :=
  CastRingHomSeparableCondition_24 → CastRingHomSeparableCondition_14 → CastRingHomSeparableCondition_76

def CorollariesCondition_618 : Prop := CastRingHomSeparableCondition_76 → CastRingHomSeparableCondition_81

end Corollaries
