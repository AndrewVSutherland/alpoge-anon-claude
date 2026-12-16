import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroundNumberFieldCondition2
import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.GeneratedCotangent

def NumberFieldMvPolynomialCondition_72 : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (r : ℕ) (c : A.Charts (r + 1))
    (s : MvPolynomial (Fin (r + 1)) K) (e : ℕ), s.IsHomogeneous e → (∃ P y, c.EtaleCoordinates_2 P y ∧ aeval y s ≠ 0) →
    (∀ (f : MvPolynomial (Fin (r + 1)) K) (m : ℕ), f.IsHomogeneous m →
      (∀ P y, c.EtaleCoordinates_2 P y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) K,
        ∀ P y, c.EtaleCoordinates_2 P y → y j = 1 → aeval y f = aeval y (s * t)) →
    ∀ ε > (0 : ℝ), ∃ (Z : Set A.X.left) (B : ℕ → ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (F : Ground) [NumberField F] (h : K ≤ F)
      (P : A.Point (algebraMap K Algebraic)) (z : Fin (r + 1) → F), c.EtaleCoordinates_2 P (fun l => z l) →
      (∃ H : Subgroup (A.Point (algebraMap K Algebraic)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ Z) ∨
        (e - ε) * logHeight z ≤ sumInProof_2 z (eval₂ (IntermediateField.inclusion h : K →+* F) z s) e +
          B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldMvPolynomialCondition_65 : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (r : ℕ) (c : A.Charts (r + 1)) (n : ℕ)
    (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) → ∀ W : Set A.X.left, IsClosed W →
    (∀ P y, c.EtaleCoordinates_2 P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W) →
    (∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ) →
    ∀ ε > (0 : ℝ), ∃ (Z : Set A.X.left) (B : ℕ → ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (F : Ground) [NumberField F] (h : K ≤ F)
      (P : A.Point (algebraMap K Algebraic)) (z : Fin (r + 1) → F), c.EtaleCoordinates_2 P (fun l => z l) →
      (∃ H : Subgroup (A.Point (algebraMap K Algebraic)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ Z) ∨
        (e - ε) * logHeight z ≤ logHeight (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) +
          B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AbelianSetting
