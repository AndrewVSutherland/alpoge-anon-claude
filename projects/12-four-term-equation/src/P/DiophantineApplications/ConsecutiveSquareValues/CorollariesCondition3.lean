module
public import Mathlib

@[expose] public section

namespace Corollaries.SubmoduleConditionDetCondition

def InjectiveIsSquareCondition : Prop :=
  ∃ B : ℕ, ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
    {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def IsSquareEncardCondition : Prop :=
  ∃ B : ℕ, ∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ B

def EncardIsSquareCondition : Prop :=
  ∃ B : ℕ, ∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) →
    A'.encard ≤ B

def IsSquareEncardCondition_2 : Prop :=
  ∃ B : ℕ, ∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ B

def InjectiveIsSquareCondition_2 : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D →
    Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
      ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def InjectiveEncardCondition : Prop :=
  ∃ B : ℕ, ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) →
    {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def CorollariesCondition_492 : Prop := InjectiveIsSquareCondition → IsSquareEncardCondition

def CorollariesCondition_608 : Prop := InjectiveIsSquareCondition → EncardIsSquareCondition

def CorollariesCondition_641 : Prop := InjectiveIsSquareCondition → IsSquareEncardCondition_2

def CorollariesCondition_647 : Prop := InjectiveIsSquareCondition → InjectiveIsSquareCondition_2

def CorollariesCondition_670 : Prop := InjectiveIsSquareCondition → InjectiveEncardCondition

def CorollariesCondition_661 : Prop := EncardIsSquareCondition → IsSquareEncardCondition_2

def CorollariesCondition_524 : Prop := EncardIsSquareCondition → InjectiveIsSquareCondition_2

end Corollaries.SubmoduleConditionDetCondition
