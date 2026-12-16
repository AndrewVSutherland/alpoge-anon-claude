import P.BombieriLangHeights.GeneralTypeModels.LogLiftCondition

namespace Arithmetic.ProjectiveHeights

open IntermediateField

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def RegularInProof {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def AlgebraicClosureRatFuncCarrier : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ RegularInProof D m g ∧ ∀ i, RegularInProof D m (g * z i)

def BirationalImpl (m₀ : ℕ → ℕ) : Prop := ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (z : Fin n → K) (D : Fin n → Derivation k K K), (∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) →
    AlgebraicClosureRatFuncCarrier k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
      adjoin k {a | ∃ g g', RegularInProof D (m₀ n) g ∧ RegularInProof D (m₀ n) g' ∧ a = g / g'} = ⊤

def IsCMConditionCoeffConditionCondition : Prop := ∀ m₀, (∀ n, 0 < m₀ n) → BirationalImpl m₀ → CoeffCondition fun n => n * m₀ n

end Arithmetic.ProjectiveHeights
