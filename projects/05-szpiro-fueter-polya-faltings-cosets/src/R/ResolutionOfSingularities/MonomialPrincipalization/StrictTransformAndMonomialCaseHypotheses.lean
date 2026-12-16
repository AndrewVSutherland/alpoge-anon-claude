import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformLiftOfClosedImmersion
import R.ResolutionOfSingularities.StrictTransforms.ControlledTransform
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.StrictTransforms.PowerContainmentAndOrderLocus
import R.ResolutionOfSingularities.StrictTransforms.ControlledTransformOrderBound
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem orderAt_controlledTransform_le_of_orderAt_eq_on_center :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.objSpec) →
          HasStrictNormalCrossingsWith T.objSpec Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowupAlongIdealSheaf π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, orderAt J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    idealSheafData π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (idealSheafData π Z).support, orderAt J' x' ≤ (c : ℕ∞) := by
  intro T hT Z hZsm hZsnc X' π hπ J c hJImpl J' hJ' x' hx'
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.objSpec := hT.smooth
  have hN : AlgebraicGeometry.IsNoetherian T.scheme := hT.isNoetherianImpl
  have hlocNoeth : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have hLN' : AlgebraicGeometry.IsLocallyNoetherian X' :=
    isLocallyNoetherian_of_isBlowupAlongIdealSheaf π Z hπ
  have hsub : (Z.support : Set ↥T.scheme) ⊆ orderAtLeastLocus J c := by
    intro x hx
    exact (mem_orderAtLeastLocus_iff J c x).2 (hJImpl x hx).ge
  have hI : J ≤ Z ^ c :=
    le_pow_of_hasStrictNormalCrossingsWith T.objSpec Z J T.boundary hZsnc c hsub
  have hControlledTransformIdentity : J' = controlledTransform_2 π Z J c hπ hI :=
    eq_controlledTransform_of_mul_eq_comap π Z J c hπ hI J' hJ'
  rw [hControlledTransformIdentity]
  refine orderAt_controlledTransform_le_of_orderAt_image_le T.base T.objSpec π Z T.boundary
    hZsnc hπ J c hI x' ?_
  have h1 : π x' ∈ (Z.support : Set ↥T.scheme) :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.1
      (by rw [← comapIdentity_3 π Z]; exact hx')
  exact le_of_eq (hJImpl _ h1)

structure StrictTransformAndMonomialCaseHypotheses : Prop where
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
  monomial : MonomialCaseHypotheses.{u}

theorem OrderReductionHypotheses_3.of_strictTransformHypotheses (h : StrictTransformAndMonomialCaseHypotheses.{u}) :
    OrderReductionHypotheses_3.{u} where
  controlledTransform_orderAt_le := orderAt_controlledTransform_le_of_orderAt_eq_on_center
  strictTransform_components := h.strictTransform_components
  monomial := h.monomial

theorem isMaxOrderReductionGtCanonical
    (h : StrictTransformAndMonomialCaseHypotheses.{u}) (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (n : ℕ) (A B : PrincipalizationAssignment.{u})
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) :
    IsMaxOrderReduction (fun d => d ≤ n) ((canonicalAlgorithmRules hres).maxOrderFamily A) A :=
  endImpl
    (OrderReductionHypotheses_3.of_strictTransformHypotheses h) hres n A B hspec

end FunctorialResolution

end
