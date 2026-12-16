import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroundNumberFieldCondition2
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CoeffHeight

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent

def AbelianVariety.Charts.PointAlgebraMapCondition {F : Ground} {A : AbelianVariety F} {r n : ℕ} (c : A.Charts (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.Point (algebraMap F Algebraic)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.EtaleCoordinates_2 P x →
    c.EtaleCoordinates_2 Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.EtaleCoordinates_2 (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)

def OffCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.EtaleCoordinates_2 P y ∧ Set.range P.left ⊆ X)) → c.PointAlgebraMapCondition X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F), c.EtaleCoordinates_2 P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Algebraic)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AdditionLawsExist : Prop :=
  ∀ (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ ∧
      (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.EtaleCoordinates_2 P y ∧ Set.range P.left ⊆ X)) ∧ c.PointAlgebraMapCondition X law

end AbelianSetting
