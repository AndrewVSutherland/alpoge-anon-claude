module
public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition3
public import P.DiophantineApplications.ConsecutiveSquareValues.CoprimeConditionCondition
public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition4

@[expose] public section

namespace Corollaries.SubmoduleConditionDetCondition

open Polynomial AbcStatement

def IsSquareCondition_9 : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D → (∀ i, a i ≠ 0) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def IsSquareNatDegreeCondition_2 : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def MvPolynomialIsHomogeneousCondition_94 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → IsSmoothFormImpl F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, (MvPolynomial.eval x F = 1 ∨ MvPolynomial.eval x F = -1) →
        MvPolynomial.eval x G = 0

def CorollariesCondition_601 : Prop := InjectiveIsSquareCondition → IsSquareCondition_9

def CorollariesSeparableCondition : Prop := Corollaries.SeparableCondition → IsSquareNatDegreeCondition_2

def PairConditionCondition_22 : Prop := PairCondition_2 → MvPolynomialIsHomogeneousCondition_94

end Corollaries.SubmoduleConditionDetCondition
