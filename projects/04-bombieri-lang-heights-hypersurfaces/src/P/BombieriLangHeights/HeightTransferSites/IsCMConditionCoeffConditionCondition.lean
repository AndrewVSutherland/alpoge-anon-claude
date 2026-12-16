import P.BombieriLangHeights.HeightTransferSites.LogLiftCondition

namespace Arithmetic.LogarithmicHeights

open IntermediateField

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (D : Fin n → Derivation k K K)
  (μ : ValuationSubring K → ℕ)

def ValuationSubringSubalgebraCondition (m : ℕ) (g : K) : Prop := ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
  (∀ c : k, algebraMap k K c ∈ O) → ∀ π : O, Irreducible π → ∃ u : Fin n → O,
    O.valuation (g * π ^ (m - m ⌈/⌉ μ O)) ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m

def insertDistinct_2 (m : ℕ) : IntermediateField k K := adjoin k {a | ∃ g g', ValuationSubringSubalgebraCondition D μ m g ∧ ValuationSubringSubalgebraCondition D μ m g' ∧ a = g / g'}
end

def IsCMCondition (m₀ : ℕ → ℕ) : Prop := ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (z : Fin n → K) (D : Fin n → Derivation k K K), (⊤ : IntermediateField k K).FG →
  (∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) → IsTranscendenceBasis k z →
  (Matrix.of fun i j => D i (z j)) = 1 → ∀ (μ : ValuationSubring K → ℕ) (T : Finset K),
    (∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) → (∃ l, Algebra.IsAlgebraic (insertDistinct_2 D μ l) K) → insertDistinct_2 D μ (m₀ n) = ⊤

def IsCMConditionCoeffConditionCondition : Prop := ∀ m₀, (∀ n, 0 < m₀ n) → IsCMCondition m₀ → CoeffCondition fun n => n * m₀ n

end Arithmetic.LogarithmicHeights
