import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.MaxOrderReduction
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.StrictTransformAndMonomialCaseHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.CoordinateSubspaceIdeal
import R.ResolutionOfSingularities.MonomialPrincipalization.IntersectionComponentCodimension
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderAtComapEqOfNotMemExceptionalIdeal
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

namespace MonomialCenterCase

structure SectionsConesFramesSeparatesData : Prop where
  center_smooth :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ intersectionComponents T.boundary J,
          ∀ (hopImpl : IsOpen (⇑(intersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            AlgebraicGeometry.Smooth
              ((componentUnionIdeal T.boundary J 𝒞 hopImpl).subschemeι ≫ T.objSpec)
  center_snc :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ intersectionComponents T.boundary J,
          ∀ (hopImpl : IsOpen (⇑(intersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            HasStrictNormalCrossingsWith T.objSpec (componentUnionIdeal T.boundary J 𝒞 hopImpl) T.boundary
  blowup_total_transform :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.objSpec) →
          HasStrictNormalCrossingsWith T.objSpec Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowupAlongIdealSheaf π Z →
              ∀ D ∈ T.boundary,
                ∀ x' : ↥X',
                  ∃ (U' : X'.Opens) (ε : ℕ),
                    x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                        (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)
                          ⊆ (D.support : Set ↥T.scheme)) ∧
                      (D.comap π).comap U'.ι =
                        (strictTransform π Z D).comap U'.ι *
                          (idealSheafData π Z).comap U'.ι ^ ε
  components_subset_divisor_iff :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ intersectionComponents T.boundary J,
          ∀ i : Fin T.boundary.length,
            C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J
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

theorem monomialCaseHypotheses_of_monomialCenterHypotheses (h : SectionsConesFramesSeparatesData.{u}) : MonomialCaseHypotheses.{u} where
  card_lt_dim := MonomialCodimension.card_lt_krullDimSucc_of_nonempty
  center_smooth := h.center_smooth
  center_snc := h.center_snc
  blowup_total_transform := h.blowup_total_transform
  components_subset_divisor_iff := h.components_subset_divisor_iff
  transformed_components := h.transformed_components
  markedIdealWithBoundaryIs := MonomialChart.markedIdealWithBoundaryIs
  orderAt_comap_off_exceptional := fun T hT X' π Z hπ x' hx' A =>
    orderAt_comap_eq_of_notMem_exceptionalIdeal T hT Z X' π hπ x' hx' A
  orderAt_boundary_eq_one := MonomialChart.orderAt_boundary_eq_one

end MonomialCenterCase

namespace StrictTransformCase

structure SectionsConesFramesSeparatesData : Prop extends MonomialCenterCase.SectionsConesFramesSeparatesData.{u} where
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

theorem strictTransformHypotheses_of_residualHypotheses (h : SectionsConesFramesSeparatesData.{u}) : StrictTransformAndMonomialCaseHypotheses.{u} where
  strictTransform_components := h.strictTransform_components
  monomial := MonomialCenterCase.monomialCaseHypotheses_of_monomialCenterHypotheses h.toSectionsConesFramesSeparatesData

theorem isMaxOrderReduction_canonicalAlgorithmRules (h : SectionsConesFramesSeparatesData.{u})
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (n : ℕ) (A B : PrincipalizationAssignment.{u})
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) :
    IsMaxOrderReduction (fun d => d ≤ n) ((canonicalAlgorithmRules hres).maxOrderFamily A) A :=
  isMaxOrderReductionGtCanonical
    (strictTransformHypotheses_of_residualHypotheses h) hres n A B hspec

end StrictTransformCase

end FunctorialResolution
