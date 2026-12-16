import P.ExplicitAbelianVarieties.SearchProcedure.AbelianVariety

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def GroundNumberFieldCondition_8 : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (X : Set A.X.left), IsClosed X →
    ∀ Γ : Subgroup (A.Point (algebraMap K Algebraic)), Γ.FG →
      ∃ s : Finset (A.Point (algebraMap K Algebraic) × Subgroup (A.Point (algebraMap K Algebraic))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def GroundNumberFieldCondition_12 : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (m : ℕ) (c : A.Charts m) (X : Set A.X.left), IsClosed X →
    ∃ B : ℕ → ℝ, ∀ (F : Ground) [NumberField F], K ≤ F →
      ∀ (P : A.Point (algebraMap K Algebraic)) (z : Fin m → F), c.EtaleCoordinates_2 P (fun l => z l) →
        Set.range P.left ⊆ X →
        (∃ H : Subgroup (A.Point (algebraMap K Algebraic)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AbelianSetting
