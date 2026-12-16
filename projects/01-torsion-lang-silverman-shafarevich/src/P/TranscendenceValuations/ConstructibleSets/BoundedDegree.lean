import P.TranscendenceValuations.ErgodicHeights.Height

set_option autoImplicit false
noncomputable section
namespace DynamicalSetting
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}
def isGaloisLeFinrank (C : ℕ) (P : Set (Fin (N + 1) → k)) : Set (Fin (N + 1) → k) :=
  {x | x ≠ 0 ∧ ∀ A : MvPolynomial (Fin (N + 1)) k, A.totalDegree ≤ C → (∀ y ∈ P, eval y A = 0) → eval x A = 0}
def CutOutInWeightImpl (D : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := isGaloisLeFinrank D Y = Y ∧ ∀ y ∈ Y, ∀ c : k, c ≠ 0 → c • y ∈ Y
def BoundedDegreeCutOutInWeightCondition (n : ℕ) (P : Set (Fin (N + 1) → k)) : Prop := ∃ x : Fin n → Fin (N + 1) → k, ∀ y ∈ P, ∃ i, ∃ c : k, y = c • x i
def MvPolynomialIsHomogeneousAlgebraic.BoundedDegreeImpl (f : MvPolynomialIsHomogeneousAlgebraic k N d) (D C : ℕ) : Prop := ∀ Y, CutOutInWeightImpl D Y →
  MvPolynomialEvalCondition_8 (f.cardLeFinrank ∩ Y) (isGaloisLeFinrank C (f.cardLeFinrank ∩ Y)) ∧ ∀ n, BoundedDegreeCutOutInWeightCondition n (f.cardLeFinrank ∩ Y) → BoundedDegreeCutOutInWeightCondition C (f.cardLeFinrank ∩ Y)
def BoundedDegreeHeightCondition : Prop := ∀ (N d D : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d), 2 ≤ d → ∃ C, f.BoundedDegreeImpl D C
def HeightCoeffCondition : Prop := ∀ (N d D : ℕ) (H : ℝ), 2 ≤ d → ∃ C : ℕ, ∃ ε > (0 : ℝ), ∀ f : MvPolynomialIsHomogeneousAlgebraic AlgebraicClosureCarrier N d, (∀ i m, heightImpl ![1, (f.F i).coeff m] ≤ H) →
  f.BoundedDegreeImpl D C ∧ ∀ Y, CutOutInWeightImpl D Y → ∀ η ∈ Set.Ioc 0 ε, ∃ Z, CutOutInWeightImpl C Z ∧ f.small η ∩ Y ⊆ Z ∧ Z ⊆ Y ∧ MvPolynomialEvalCondition_8 (f.small (C * η)) Z
end DynamicalSetting
