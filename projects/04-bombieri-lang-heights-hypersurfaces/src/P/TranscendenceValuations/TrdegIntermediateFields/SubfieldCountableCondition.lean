import P.TranscendenceValuations.TrdegIntermediateFields.Quantitative

set_option autoImplicit false
namespace UniformPoints.IsTranscendenceBasisAtTopTheory
open IntermediateField GT
section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (D : Fin n → Derivation k K K) (μ : ValuationSubring K → ℕ)
def ValuationSubringSubalgebraCondition (m : ℕ) (g : K) : Prop := ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) → ∀ π : O, Irreducible π →
  ∃ u : Fin n → O, O.valuation (g * π ^ (m - m ⌈/⌉ μ O)) ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m
def insertDistinct_2 (m : ℕ) : IntermediateField k K := adjoin k {a | ∃ g g', ValuationSubringSubalgebraCondition D μ m g ∧ ValuationSubringSubalgebraCondition D μ m g' ∧ a = g / g'}
end
def ArithmeticRelativeFormCarrier (p : ∀ (n : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K], (Fin n → Derivation k K K) → Prop) : Prop :=
  ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
    (⊤ : IntermediateField k K).FG → UniformBounds.NumberFieldHeightOneSpectrum k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → p n k K D
def IsCMCondition : Prop := ArithmeticRelativeFormCarrier fun n _ K _ _ _ D => ∀ (μ : ValuationSubring K → ℕ) (T : Finset K), (∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) →
  (∃ l, Algebra.IsAlgebraic (insertDistinct_2 D μ l) K) → ∀ m ≥ 2 ^ 2 ^ (n + 12), insertDistinct_2 D μ m = ⊤
def GeneralTypeAdjoinCondition : Prop := ArithmeticRelativeFormCarrier fun n k K _ _ _ D => GeneralType k K → ∀ m ≥ 2 ^ 2 ^ (n + 12), adjoin k {a | ∃ g g', Regular D m g ∧ Regular D m g' ∧ a = g / g'} = ⊤
def SubfieldCountableCondition_4 : Prop := ArithmeticRelativeFormCarrier fun n k K _ _ _ D => IsAlgClosed k → GeneralType k K → ∀ v : ℝ,
  (∀ᶠ j : ℕ in Filter.atTop, (Module.finrank k (Submodule.span k {g | Regular D j g}) : ℝ) ≤ v * j ^ n) → Finite (K ≃ₐ[k] K) ∧ (Nat.card (K ≃ₐ[k] K) : ℝ) ≤ 2 ^ (n * 2 ^ (n + 13)) * v
end UniformPoints.IsTranscendenceBasisAtTopTheory
