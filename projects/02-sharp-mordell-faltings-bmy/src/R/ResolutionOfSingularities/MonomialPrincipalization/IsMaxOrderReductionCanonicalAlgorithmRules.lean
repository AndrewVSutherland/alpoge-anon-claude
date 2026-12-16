import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.TotalTransform
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialCenterHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.ComponentUnionIdeal
import R.ResolutionOfSingularities.MonomialPrincipalization.ComponentsInSupport
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace MonomialStrictTransformComponents

structure SectionsConesFramesSeparatesData : Prop where
  transformed_components :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ intersectionComponents T.boundary J₀,
          ∀ (hopImpl : IsOpen (⇑(intersectionIdeal T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞))
            (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
            IsBlowupAlongIdealSheaf π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ intersectionComponents
                    (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary)
                    (Finset.image
                      (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl) T.boundary) J),
                  ∀ finiteIndexInProof : ↥X', IsGenericPoint finiteIndexInProof C' →
                    finiteIndexInProof ∉ (idealSheafData π
                        (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl)).support ∧
                      ∃ C ∈ intersectionComponents T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((idealSheafData π
                                (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl)).support :
                                  Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π finiteIndexInProof = ξ
  strictTransform_components :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.objSpec) →
          HasStrictNormalCrossingsWith T.objSpec Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowupAlongIdealSheaf π Z →
              ∀ D ∈ T.boundary,
                ∀ C' : Set ↥X',
                  IsIrreducibleComponentOf C' ((strictTransform π Z D).support : Set ↥X') →
                    ∃ (finiteIndexInProof : ↥X') (C : Set ↥T.scheme),
                      C' = closure ({finiteIndexInProof} : Set ↥X') ∧
                        finiteIndexInProof ∉ (idealSheafData π Z).support ∧
                          IsIrreducibleComponentOf C (D.support : Set ↥T.scheme) ∧
                            ¬ C ⊆ (Z.support : Set ↥T.scheme) ∧
                              C = closure ({π finiteIndexInProof} : Set ↥T.scheme)

theorem strictTransformHypotheses_of_transformedComponents (h : SectionsConesFramesSeparatesData.{u}) :
    StrictTransformCase.SectionsConesFramesSeparatesData.{u} where
  center_smooth := MonomialCenterGeometry.center_smooth
  center_snc := MonomialCenterGeometry.center_snc
  blowup_total_transform := _root_.FunctorialResolution.comap_eq_strictTransform_mul_exceptionalIdeal_pow
  components_subset_divisor_iff := _root_.FunctorialResolution.components_subset_divisor_iff
  transformed_components := h.transformed_components
  strictTransform_components := h.strictTransform_components

theorem isMaxOrderReduction_canonicalAlgorithmRules (h : SectionsConesFramesSeparatesData.{u})
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (n : ℕ) (A B : PrincipalizationAssignment.{u})
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) :
    IsMaxOrderReduction (fun d => d ≤ n) ((canonicalAlgorithmRules hres).maxOrderFamily A) A :=
  StrictTransformCase.isMaxOrderReduction_canonicalAlgorithmRules
    (strictTransformHypotheses_of_transformedComponents h) hres n A B hspec

end MonomialStrictTransformComponents

end FunctorialResolution

end
