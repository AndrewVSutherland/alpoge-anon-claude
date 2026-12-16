import P.EffectiveFaltingsCosets.GroupSchemeLogForms.EtaleCoordinates

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField

def NumberFieldMvPolynomialCondition_71 : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (X : Set A.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup (A.Point (algebraMap K Algebraic)), Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (A.Point (algebraMap K Algebraic) × Subgroup (A.Point (algebraMap K Algebraic))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

namespace GrpOverSpecDomainData

def NumberFieldMvPolynomialCondition_71 : Prop :=
  ∀ (K : Ground) [NumberField K] (G : GrpOverSpecDomainData K) (X : Set G.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup G.PointImpl, Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (G.PointImpl × Subgroup G.PointImpl), ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def DimConditionCondition_2 : Prop :=
  ∀ (K : Ground) [NumberField K] (G : GrpOverSpecDomainData K) (X : Set G.X.left), IsClosed X →
    ∃ s : Finset (G.PointImpl × Subgroup G.PointImpl),
      ∀ P, (IsOfFinOrder P ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

end GrpOverSpecDomainData
end AbelianSetting
