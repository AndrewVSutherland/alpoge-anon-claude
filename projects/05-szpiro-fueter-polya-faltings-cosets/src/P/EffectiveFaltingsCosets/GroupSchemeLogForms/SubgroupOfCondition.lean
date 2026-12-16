import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroundNumberFieldCondition2
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.LiftPairCondition

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Corollaries.LogCotangent MvPolynomial

def GroundAbelianVarietyCondition : Prop :=
  ∀ (K : Ground) (A : AbelianVariety K) (r : ℕ) (c : A.Charts (r + 1)),
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (T : MvPolynomialGroupMapIdDualNumberData ρ)
      (e : Additive (A.Point (algebraMap K Algebraic)) ≃+ T.Pt Algebraic), Homogeneous ρ ∧ (∀ j, T.CommGroupTopologicalSpaceOpenData j) ∧
      ∀ P y, T.SrcCompatAevalIffTgtData (e (.ofMul P)) y ↔ c.EtaleCoordinates_2 P y

def GroundAbelianVarietyCondition_2 : Prop :=
  ∀ (K : Ground) (A : AbelianVariety K) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), Homogeneous σ ∧
      ∀ P y, c.EtaleCoordinates_2 P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def GroundNumberFieldCondition_10 : Prop := ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), ∃ m, Nonempty (A.Charts m)

def GroupConditionCondition : Prop :=
  GroundNumberFieldCondition_10 → GroundAbelianVarietyCondition → GroundAbelianVarietyCondition_2 → DependentEqnMvPolynomialDependent → GroupCondition → GroundNumberFieldCondition_8

def SubgroupOfCondition_2 : Prop := GroundAbelianVarietyCondition → GroundAbelianVarietyCondition_2 → DependentEqnMvPolynomialDependent → subgroupOfInProof → GroundNumberFieldCondition_12

end AbelianSetting
