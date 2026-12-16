module
public import P.DiophantineApplications.AbcStatementSettings.IsSmoothForm
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition

@[expose] public section

namespace Corollaries.SubmoduleConditionDetCondition

open AbcStatement MvPolynomial

def MvPolynomialIsHomogeneousCondition_91 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → IsSmoothFormImpl F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def MvPolynomialIsHomogeneousCondition_104 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 2 * n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N →
    IsSmoothFormImpl F → ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ¬ F ∣ G ∧ ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 →
        IsPowerful (eval x F) → eval x G = 0

def PairConditionCondition_30 : Prop := PairCondition_2 → MvPolynomialIsHomogeneousCondition_91

def PairConditionCondition_16 : Prop := PairCondition_2 → MvPolynomialIsHomogeneousCondition_104

def CorollariesCondition_514 : Prop := MvPolynomialIsHomogeneousCondition_63 → MvPolynomialIsHomogeneousCondition_91

def CorollariesCondition_691 : Prop := MvPolynomialIsHomogeneousCondition_63 → MvPolynomialIsHomogeneousCondition_104

end Corollaries.SubmoduleConditionDetCondition
