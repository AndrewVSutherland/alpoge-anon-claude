import P.EffectiveFaltingsCosets.GroupSchemeLogForms.NumberFieldMvPolynomialCondition2
import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.NumberFieldMvPolynomialCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SubgroupOfCondition

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj Corollaries.LogCotangent MvPolynomial

def SpaceIsOpenCondition_5 : Prop :=
  ∀ (K : Ground) (A : AbelianVariety K) (r : ℕ) (c : A.Charts (r + 1)),
    (∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m → ∃ Z : Set A.X.left, IsClosed Z ∧
      ∀ P y, c.EtaleCoordinates_2 P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0)) ∧
    ∀ Y Z : Set A.X.left, IsClosed Y → IsClosed Z →
      (∀ P : A.Point (algebraMap K Algebraic), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) → Y ⊆ Z

def SubgroupOfCondition : Prop := GroundAbelianVarietyCondition → DependentEqnMvPolynomialDependent → SpaceIsOpenCondition_5 → NumberFieldMvPolynomialCondition_62 →
  Corollaries.LogCotangent.NumberFieldMvPolynomialCondition_72 → AbelianSetting.NumberFieldMvPolynomialCondition_72

def SubgroupOfCondition_3 : Prop := GroundAbelianVarietyCondition → GroundAbelianVarietyCondition_2 → DependentEqnMvPolynomialDependent → SpaceIsOpenCondition_5 → NumberFieldMvPolynomialCondition_62 →
  Corollaries.LogCotangent.NumberFieldMvPolynomialCondition_65 → AbelianSetting.NumberFieldMvPolynomialCondition_65

end AbelianSetting
