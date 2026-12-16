import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformLiftOfClosedImmersion
import R.ResolutionOfSingularities.StrictTransforms.ExceptionalMonomialOrder
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheafFieldBaseChange
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.ComapSubschemeIso
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.GeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.MaxOrderReduction
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.CoordinateSubspaceIdeal
import R.ResolutionOfSingularities.MonomialPrincipalization.IntersectionComponents
import R.ResolutionOfSingularities.MonomialPrincipalization.IntersectionComponentsFlatBaseChange
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.EtaleCoordinates.MonomialPartAlongDivisor
import R.ResolutionOfSingularities.MonomialPrincipalization.BoundaryRelabeling
import R.ResolutionOfSingularities.EtaleCoordinates.MonomialSplittingFlatPullback
import R.ResolutionOfSingularities.EtaleCoordinates.MonomialSplittingUniqueness
import R.ResolutionOfSingularities.DerivativeIdeals.LocallyBoundedOrder
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionNonincreasing
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedSequenceTransforms
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

structure MonomialCaseHypotheses : Prop where
  card_lt_dim :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (J : Finset (Fin T.boundary.length)),
        (intersectionComponents T.boundary J).Nonempty → J.card < krullDimSucc T.scheme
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
              ∀ D ∈ T.boundary, ∀ (x' : ↥X'),
                ∃ (U' : X'.Opens) (ε : ℕ),
                  x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                    (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                      (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme) ⊆
                        (D.support : Set ↥T.scheme)) ∧
                    (D.comap π).comap U'.ι =
                      (strictTransform π Z D).comap U'.ι *
                        (idealSheafData π Z).comap U'.ι ^ ε
  components_subset_divisor_iff :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ intersectionComponents T.boundary J,
          ∀ (i : Fin T.boundary.length),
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
                  ∀ (finiteIndexInProof : ↥X'), IsGenericPoint finiteIndexInProof C' →
                    finiteIndexInProof ∉ (idealSheafData π (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl)).support ∧
                      ∃ C ∈ intersectionComponents T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((idealSheafData π
                                (componentUnionIdeal T.boundary J₀ 𝒞 hopImpl)).support :
                                  Set ↥X')) ∧
                            ∀ (ξ : ↥T.scheme), IsGenericPoint ξ C → π finiteIndexInProof = ξ
  markedIdealWithBoundaryIs :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (J : Finset (Fin T.boundary.length)),
        AlgebraicGeometry.Smooth ((intersectionIdeal T.boundary J).subschemeι ≫ T.objSpec)
  orderAt_comap_off_exceptional :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData),
        IsBlowupAlongIdealSheaf π Z →
          ∀ x' ∉ (idealSheafData π Z).support,
            ∀ (A : T.scheme.IdealSheafData), orderAt (A.comap π) x' = orderAt A (π x')
  orderAt_boundary_eq_one :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ D ∈ T.boundary, ∀ x ∈ D.support, orderAt D x = 1

theorem monomialGeometryHypotheses_of_monomialCaseHypotheses (hR : MonomialCaseHypotheses.{u}) :
    MonomialGeometryHypotheses.{u} where
  card_lt_dim := hR.card_lt_dim
  mapsToEqComponentUnionIdeal := by
    intro T hT Y k' hk q g hg hT' J 𝒞 h𝒞 hopImpl
    exact FunctorialResolution.mapsToEqComponentUnionIdeal T hT Y k' q g hT' J 𝒞 h𝒞 hopImpl
  center_smooth := hR.center_smooth
  center_snc := hR.center_snc
  center_support := by
    intro T hT J 𝒞 h𝒞 hopImpl
    exact FunctorialResolution.componentUnionIdeal_support_eq_sUnion T hT J 𝒞 h𝒞 hopImpl
  blowup_total_transform := hR.blowup_total_transform
  existsIntersectionComponentsBoundary := by
    intro T hT Y k' hk q g hg hT' J C' hC'
    exact FunctorialResolution.existsIntersectionComponentsBoundary T hT Y k' q g hT' J C' hC'
  existsIntersectionComponentsPullback := by
    intro T hT Y k' hk q g hg hT' J C hC y hy
    exact FunctorialResolution.existsIntersectionComponentsPullback T hT Y k' q g hT' J C hC y hy
  smooth_components_down := by
    intro T hT Y q h hsmImpl hq hV J C' hC'
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.pullbackOverField Y T.base q h).IsAdmissibleImpl := by
      rw [MarkedIdealWithBoundary.pullbackOverField_eq_pullbackAlong]
      exact hV
    have e : pullbackOverFieldIndex T Y T.base q h = pullbackAlongIndex T Y q h := by
      funext j
      apply Fin.ext
      rw [pullbackOverFieldIndex_val, pullbackAlongIndex_val]
    have hC'' : C' ∈ intersectionComponents (T.pullbackOverField Y T.base q h).boundary
        (Finset.image (pullbackOverFieldIndex T Y T.base q h) J) := by
      rw [e]
      exact hC'
    exact FunctorialResolution.existsIntersectionComponentsBoundary T hT Y T.base q h hV' J C' hC''
  smooth_components_up := by
    intro T hT Y q h hsmImpl hq hV J C hC y hy
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.pullbackOverField Y T.base q h).IsAdmissibleImpl := by
      rw [MarkedIdealWithBoundary.pullbackOverField_eq_pullbackAlong]
      exact hV
    have e : pullbackOverFieldIndex T Y T.base q h = pullbackAlongIndex T Y q h := by
      funext j
      apply Fin.ext
      rw [pullbackOverFieldIndex_val, pullbackAlongIndex_val]
    obtain ⟨C', hHyC, hyC', hgen⟩ :=
      FunctorialResolution.existsIntersectionComponentsPullback T hT Y T.base q h hV' J C hC y hy
    refine ⟨C', ?_, hyC', hgen⟩
    rw [← e]
    exact hHyC
  irreducibleComponentsBoundary := by
    intro T hT J C hC C' hC' hNeInProof
    exact FunctorialResolution.intersectionComponents_disjoint_of_smooth T J (hR.markedIdealWithBoundaryIs T hT J) C C' hC hC' hNeInProof
  intersectionComponentsBoundary := by
    intro T hT J
    exact FunctorialResolution.intersectionComponentsBoundary T hT J
  components_subset_divisor_iff := hR.components_subset_divisor_iff
  transformed_components := hR.transformed_components
  level_schemeDim_le := by
    intro T hT s i hi
    have h := MarkedIdealWithBoundary.transformAt_dim_le FunctorialResolution.dimensionNonincreasingAlongBlowups hT s i hi
    rwa [MarkedIdealWithBoundary.transformAt_dim] at h
  markedIdealWithBoundaryIs := hR.markedIdealWithBoundaryIs
  level_valid := by
    intro T hT s i hi
    exact MarkedIdealWithBoundary.IsAdmissibleImpl.existsLogCard FunctorialResolution.effectiveCartierSupportContainsNoComponent hT s i hi
  orderAt_bounded := by
    intro T hT I hI
    exact FunctorialResolution.exists_orderAt_le T hT I hI
  orderAt_comap_off_exceptional := hR.orderAt_comap_off_exceptional
  orderAt_boundary_eq_one := hR.orderAt_boundary_eq_one
  sUnion_isOpen := by
    intro T hT J 𝒞 h𝒞
    exact FunctorialResolution.isOpen_preimage_sUnion_intersectionComponents T hT J (hR.markedIdealWithBoundaryIs T hT J) 𝒞 h𝒞
  withBoundary_valid := by
    intro T hT E' hE
    apply MarkedIdealWithBoundary.validOfSameNontrivialBoundary <;> assumption

structure OrderReductionHypotheses_3 : Prop where
  controlledTransform_orderAt_le :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.objSpec) →
          HasStrictNormalCrossingsWith T.objSpec Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), IsBlowupAlongIdealSheaf π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, orderAt J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    idealSheafData π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (idealSheafData π Z).support, orderAt J' x' ≤ (c : ℕ∞)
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

theorem geometricHypotheses_of_orderReductionHypotheses (hR : OrderReductionHypotheses_3.{u}) : PrincipalizationGeometryHypotheses.{u} where
  orderCertificateIsoInvariantOfMax := FunctorialResolution.orderCertificateIsoInvariantOfMax
  exceptional_components_not_subset := by
    intro T hT Z hZsm hZsnc X' π hπ J c hordImpl J' htrImpl C' hC'
    have := hT.charZero
    have := hT.smooth
    have := hT.isNoetherianImpl
    have := FunctorialResolution.isLocallyNoetherian_of_isBlowupAlongIdealSheaf π Z hπ
    refine FunctorialResolution.controlledTransform_not_subset_support T.objSpec Z T.boundary hZsnc π hπ
      J c hordImpl J' htrImpl C' hC'.1 hC'.2.1 ?_
    intro S hirr hsub hsup
    exact hC'.2.2 S hirr hsup hsub
  orderAt_baseChange := by
    intro T hT L hL hLz f I y
    have := hT.charZero
    have := hT.smooth
    exact FunctorialResolution.orderAt_comap_fieldBaseChange T.objSpec (CommRingCat.ofHom f) I y
  controlledTransform_orderAt_le := hR.controlledTransform_orderAt_le
  splitting_baseChange := by
    intro T hT L hL hLz f hV M N hs
    exact FunctorialResolution.isMonomialSplitting_comap_of_flat
      (CategoryTheory.Limits.pullback.fst T.objSpec (specMapOfFieldHom T.base L f)) hs
  splitting_smooth_pullback := by
    intro T hT Y q h hsmImpl hq hV M N hs
    exact FunctorialResolution.isMonomialSplitting_comap_of_smooth h hs
  splitting_exists := by
    intro T hT
    have := hT.charZero
    have := hT.smooth
    have := hT.locallyOfFiniteType
    have := hT.quasiCompactImpl
    have := hT.isNoetherianImpl
    exact FunctorialResolution.exists_isMonomialSplitting T.objSpec T.boundary hT.sncImpl T.ideal
      hT.nonzeroOnComponents
  splitting_unique := by
    intro T hT M N M' N' hs hs'
    have := hT.charZero
    have := hT.smooth
    have := hT.locallyOfFiniteType
    have := hT.quasiCompactImpl
    have := hT.isNoetherianImpl
    exact FunctorialResolution.isMonomialSplitting_unique T.objSpec T.boundary hT.sncImpl
      hT.nonzeroOnComponents hs hs'
  strictTransform_components := hR.strictTransform_components
  monomialInputs := monomialGeometryHypotheses_of_monomialCaseHypotheses hR.monomial

theorem endImpl (hR : OrderReductionHypotheses_3.{u})
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (n : ℕ) (A B : PrincipalizationAssignment.{u})
    (hspec : IsOrderReduction (fun d => d ≤ n) A B) :
    IsMaxOrderReduction (fun d => d ≤ n) ((canonicalAlgorithmRules hres).maxOrderFamily A) A :=
  MaxOrderReduction.isMaxOrderReduction_canonicalAlgorithmRules (geometricHypotheses_of_orderReductionHypotheses hR) hres n A B hspec

end FunctorialResolution

end
