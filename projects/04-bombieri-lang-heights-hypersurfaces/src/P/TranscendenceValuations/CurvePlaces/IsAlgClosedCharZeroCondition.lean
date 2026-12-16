import P.TranscendenceValuations.CurvePlaces.CutOutInWeight

set_option autoImplicit false
namespace UniformPoints.IsTranscendenceBasisAtTopTheory
open MvPolynomial IntermediateField GT
def FormsNcardCondition (B : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := {W : IntermediateField k L | GeneralType k W}.encard ≤ B ∧
  ∀ (W : Type) [Field W] [Algebra k W], GeneralType k W → ENat.card (W →ₐ[k] L) ≤ B
def IsAlgClosedCharZeroCondition_6 : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (N δ : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L), UniformBounds.GeneralPosition.CutOutInWeight δ X →
  (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → FormsNcardCondition (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24)) k L
def IsAlgClosedCharZeroCondition_15 : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (n v : ℕ) (z : Fin n → L) (D : Fin n → Derivation k L L), GeneralType k L →
  IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → (∀ᶠ j : ℕ in Filter.atTop, Module.finrank k (Submodule.span k {g | Regular D j g}) ≤ v * j ^ n) →
    FormsNcardCondition (2 ^ (v + 2) ^ 2 ^ (4 * n + 44)) k L
end UniformPoints.IsTranscendenceBasisAtTopTheory
