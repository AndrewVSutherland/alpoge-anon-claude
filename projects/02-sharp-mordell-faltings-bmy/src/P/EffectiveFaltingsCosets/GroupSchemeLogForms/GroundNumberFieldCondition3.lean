import P.EffectiveFaltingsCosets.GroupSchemeLogForms.EtaleCoordinates

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def GroundNumberFieldCondition_25 (α : ℕ → ℕ) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (g : ℕ) (𝓗 : ℕ → Finset (Subgroup (A.Point (algebraMap K Algebraic)))), ∀ (F : Ground) [NumberField F], K ≤ F →
      ∀ (P : A.Point (algebraMap K Algebraic)) (n : ℕ) (z : Fin (r + 1) → F), Set.range P.left ⊆ X → n ≠ 0 →
        c.EtaleCoordinates_2 (P ^ n) (fun l => z l) → ∃ H ∈ 𝓗 (finrank ℚ F), ∃ (Q : A.Point (algebraMap K Algebraic))
          (F' : Ground) (_ : NumberField F') (y : Fin (r + 1) → F'), F ≤ F' ∧ c.EtaleCoordinates_2 Q (fun l => y l) ∧
          Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧ finrank ℚ F' ≤ α (g + finrank ℚ F) * finrank ℚ F ∧
          logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

namespace GrpOverSpecDomainData

def GroundNumberFieldCondition_21 (α : ℕ → ℕ) (β : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Ground) [NumberField K] (G : GrpOverSpecDomainData K), ∃ (m : ℕ) (c : G.MatrixLinearIndependentCondition m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (g : ℕ) (𝓗 : Finset (Subgroup G.PointImpl)), ∀ (F : Ground) [NumberField F], K ≤ F →
      ∀ (P : G.PointImpl) (z : Fin m → F), c.EtaleCoordinates_2 P (fun l => z l) → Set.range P.left ⊆ X →
        ∃ H ∈ 𝓗, ∃ (Q : G.PointImpl) (F' : Ground) (_ : NumberField F') (y : Fin m → F'), F ≤ F' ∧
          c.EtaleCoordinates_2 Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧
          finrank ℚ F' ≤ α g * finrank ℚ F ∧
          logHeight y ≤ α g * c.finitePlaceLog z + β g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end GrpOverSpecDomainData
end AbelianSetting
