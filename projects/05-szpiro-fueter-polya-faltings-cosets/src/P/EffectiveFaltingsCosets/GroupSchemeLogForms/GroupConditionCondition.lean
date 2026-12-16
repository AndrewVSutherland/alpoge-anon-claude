import P.EffectiveFaltingsCosets.GroupSchemeLogForms.EtaleCoordinates
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SubgroupOfCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CorollariesLogCotangentCondition

namespace AbelianSetting.GrpOverSpecDomainData

open CategoryTheory AlgebraicGeometry MonObj NumberField Corollaries.LogCotangent MvPolynomial

def GroundNumberFieldCondition_30 : Prop :=
  ∀ (K : Ground) [NumberField K] (G : GrpOverSpecDomainData K), ∃ (r n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
    (T : MvPolynomialGroupMapIdDualNumberData ρ) (X : GroupMapIdProjData T G.t) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      X.Pt R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X)), Homogeneous ρ ∧ (∀ j, T.CommGroupTopologicalSpaceOpenData j) ∧
      ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : X.Pt R),
        (ψ S (X.map f P)).toMul.left = specMap (f : R →+* S) ≫ (ψ R P).toMul.left

def AbelianSettingCondition_2 : Prop := GroundNumberFieldCondition_10 → GroundNumberFieldCondition_30

def GroundMvPolynomialCondition : Prop :=
  ∀ (K : Ground) (G : GrpOverSpecDomainData K) (r : ℕ) (κ : Type) (ρ : κ → MvPolynomial (Fin (r + 1)) K)
    (T : MvPolynomialGroupMapIdDualNumberData ρ) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      T.Pt R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X)),
    (∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.Pt R),
      (ψ S (T.map f P)).toMul.left = specMap (f : R →+* S) ≫ (ψ R P).toMul.left) →
    (∃ c : G.MatrixLinearIndependentCondition (r + 1), (∀ o, c.CommGroupTopologicalSpaceOpenData o ↔ T.CommGroupTopologicalSpaceOpenData o) ∧
      ∀ P y, T.SrcCompatAevalIffTgtData P y ↔ c.EtaleCoordinates_2 (ψ Algebraic P).toMul y) ∧
    ∀ X : Set G.X.left, IsClosed X → ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), Homogeneous σ ∧
      ∀ P y, T.SrcCompatAevalIffTgtData P y → (Set.range (ψ Algebraic P).toMul.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def AbelianSettingCondition_3 : Prop := GroundNumberFieldCondition_30 → MvPolynomialHomogeneousCondition_6 → MvPolynomialHomogeneousCondition_4 → GroundMvPolynomialCondition → GroundNumberFieldCondition_16

def SubgroupOfCondition_2 : Prop := GroundNumberFieldCondition_16 → subgroupOfInProof → GroundNumberFieldCondition_12

def GroupConditionCondition : Prop := GroundNumberFieldCondition_16 → Corollaries.LogCotangent.GroundNumberFieldCondition_8 → GroundNumberFieldCondition_8

end AbelianSetting.GrpOverSpecDomainData
