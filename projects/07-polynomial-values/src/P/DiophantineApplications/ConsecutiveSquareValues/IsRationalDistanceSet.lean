module
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Module Polynomial

def IsRationalDistanceSet (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ t : ℚ, dist p q = t

def NumberFieldFinrankCondition_194 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → SeparableCondition_3 F

def CorollariesCondition_39 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def MonicNatDegreeCondition_9 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable →
      ¬ ∀ i : ℕ, i < M → IsPowerful (f.eval (i : ℤ))

def MonicNatDegreeCondition_7 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def EuclideanSpaceDistConditionCondition_3 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
      ∀ p ∈ S, MvPolynomial.eval (fun i => p i) P = 0

def EuclideanSpaceDistConditionCondition_5 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → ¬ Dense S

def SeparableConditionCondition_11 : Prop := SeparableCondition → CorollariesCondition_39

def SeparableConditionCondition_14 : Prop := SeparableCondition → MonicNatDegreeCondition_9

def SeparableConditionCondition_21 : Prop := SeparableCondition → MonicNatDegreeCondition_7

def CorollariesCondition_651 : Prop := NumberFieldFinrankCondition_194 → EuclideanSpaceDistConditionCondition_3

def SeparableConditionCondition_7 : Prop := SeparableCondition_2 → EuclideanSpaceDistConditionCondition_3

def SeparableConditionCondition_5 : Prop := SeparableCondition_2 → EuclideanSpaceDistConditionCondition_5

end Corollaries
