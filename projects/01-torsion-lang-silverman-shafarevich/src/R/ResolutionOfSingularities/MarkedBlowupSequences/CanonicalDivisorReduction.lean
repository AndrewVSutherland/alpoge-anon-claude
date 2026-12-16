import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.SupportKerEqRangeOfIsClosedImmersion
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionHypotheses
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothPullbackCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.ContainedComponentsIdeal
import R.ResolutionOfSingularities.MonomialPrincipalization.EmptyOrderLocus
import R.ResolutionOfSingularities.MarkedBlowupSequences.FieldBaseChangeCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderLocusFieldBaseChange
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorRestrictionFieldBaseChange
import R.ResolutionOfSingularities.MarkedBlowupSequences.RestrictedBaseChangeComparison
import R.ResolutionOfSingularities.MarkedBlowupSequences.ContainedComponentsFieldBaseChange
import R.ResolutionOfSingularities.MarkedBlowupSequences.LowerBoundaryFieldBaseChange
import R.ResolutionOfSingularities.MarkedBlowupSequences.BalancedDivisorReduction
import R.ResolutionOfSingularities.MarkedBlowupSequences.InducedSubschemePullback
import R.ResolutionOfSingularities.MarkedBlowupSequences.EmptyPulledBackCenter
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientEmbeddingCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.PrependedAmbientSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.PushedBlowupSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.BoundaryComponentsInOrderLocus
import R.ResolutionOfSingularities.MarkedBlowupSequences.NontrivialBoundaryReindexing
import R.ResolutionOfSingularities.MarkedBlowupSequences.ContainedComponentsSmoothPullback
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionStepProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientBlowupSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.LowerIdealFunctoriality
import R.ResolutionOfSingularities.MarkedBlowupSequences.LowerBoundaryData
import R.ResolutionOfSingularities.MarkedBlowupSequences.BaseChangeMorphismProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.KernelOfAmbientEmbedding
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderAlongBlowupSequence
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderAtComapEqOfNotMemExceptionalIdeal
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionNonincreasing
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

private theorem exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl →
    (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ B : T.scheme.IdealSheafData, B * DivisorReduction.containedComponentsIdeal T j hj ^ T.mult = T.ideal := by
  intro T hV _ j hj
  obtain ⟨J, hJImpl⟩ := exists_mul_pow_containedComponentsIdeal_eq_ideal T hV j hj
  refine ⟨J, ?_⟩
  rw [mul_comm]
  exact hJImpl

private theorem orderAtComapOffExceptionalLocus : OrderAtComapOffExceptionalLocus.{u} := by
  delta OrderAtComapOffExceptionalLocus
  exact fun T hT X' π Z hπ x' hx' A =>
    orderAt_comap_eq_of_notMem_exceptionalIdeal T hT Z X' π hπ x' hx' A

private theorem smoothPullbackCompatibility_of_divisorReductionTermination (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian) :
    DivisorReduction.SmoothPullbackCompatibility.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact comap_ne_top_of_surjective_2
  · intro T hV Y q h inst hq m
    exact DivisorReduction.orderAtLeastLocus_comap_of_smooth T hV Y q h hq m
  · exact DivisorReduction.isPullbackSubschemeMapOfComap
  · exact DivisorReduction.smooth_of_isPullback
  · exact DivisorReduction.lowerIdealAfterBlowup_pullbackAlong_of_smooth exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le isBlowupAlongIdealSheafScheme
  · exact DivisorReduction.lowerBoundaryAfterBlowup_sameNontrivialBoundary_of_smooth exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le
      isBlowupAlongIdealSheafScheme
  · exact DivisorReduction.containedComponentsIdeal_pullbackAlong_of_smooth_2 hfacts

private theorem fieldBaseChangeCompatibility_of_divisorReductionTermination (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian) :
    FieldBaseChangeCompatibility.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hV K inst f E' m
    exact orderAtLeastLocus_withBoundary_baseChange_eq_preimage T hV K f E' m
  · exact flat_fieldBaseChangeProjection
  · exact surjective_fieldBaseChangeProjection
  · exact containedComponentsIdeal_withBoundary_baseChange hfacts MarkedIdealWithBoundary.validOfSameNontrivialBoundary

private theorem divisorRestrictionFieldBaseChange : DivisorReduction.DivisorRestrictionFieldBaseChange.{u} := by
  refine ⟨comap_comapImpl, comapNeTop_3, ?_, ?_, ?_, ?_, ?_⟩
  · intro T j hj K inst1 inst2 f E' hjE hD I₀ E₀ I₀' schemeIdealSheafData_4 hI hE
    obtain ⟨E'', e, hs, hsuImpl, h1, h2, h3, h4, h5, h6Impl⟩ :=
      DivisorReduction.subschemeEqDivisorPullbackMap T j hj K f E' hjE hD I₀ E₀ I₀' schemeIdealSheafData_4 hI hE
    exact ⟨E'', e, hs, hsuImpl, h1.symm, h2, h3, h4, h5, h6Impl⟩
  · intro T K inst1 inst2 f E'
    exact lowerIdealWithoutBlowup_withBoundary_baseChange T K f E'
  · intro T j hj K inst1 inst2 f E' hBEImpl htake hjE
    exact DivisorReduction.lowerBoundaryWithoutBlowup_baseChange_sameNontrivialBoundary T j hj K f E' hBEImpl htake hjE
  · intro T hV hO j hj K inst1 inst2 f E' hBEImpl hjE htake hV' hpre
    exact DivisorReduction.lowerIdealAfterBlowup_fieldBaseChange exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le isBlowupAlongIdealSheafScheme T hV
      hO j hj K f E' hBEImpl.symm hjE htake hV' hpre
  · intro T hV hO j hj K inst1 inst2 f E' hBEImpl hjE htake hV' hpre
    exact DivisorReduction.lowerBoundaryAfterBlowup_fieldBaseChange exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le isBlowupAlongIdealSheafScheme T hV hO
      j hj K f E' hBEImpl.symm hjE htake hV' hpre

private theorem emptyPulledBackCenterCompatibility : DivisorReduction.EmptyPulledBackCenterCompatibility.{u} := by
  refine ⟨?_, ?_⟩
  · intro T hV hO j hj Y h htop
    exact DivisorReduction.lowerIdealAfterBlowupEqLowerIdeal exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le
      isBlowupAlongIdealSheafScheme T hV hO j hj Y h htop
  · intro T hV j hj Y h htop
    exact DivisorReduction.markedIdealWithBoundaryGtComap exists_mul_containedComponentsIdeal_pow_eq_ideal_of_orderAt_le
      isBlowupAlongIdealSheafScheme T hV j hj Y h htop

private theorem pushedBlowupSequenceProperties_canonicalAlgorithmRules (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    PushedBlowupSequenceProperties hres blowupPreservesNoetherian := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV j hj
    exact DivisorReduction.isOpen_preimage_support_containedComponentsIdeal T j hj
      (DivisorReduction.preimageSupportEqComponentsInOrderLocus_of_isAdmissible T hV j hj)
  · intro T inst j hj s hpr hmkImpl
    exact DivisorReduction.algebraicGeometryEqBoundary_2 hres blowupPreservesNoetherian T j hj s hpr hmkImpl
  · intro T inst j hj hb s hpr hmkImpl
    exact DivisorReduction.algebraicGeometryEqBoundary hres blowupPreservesNoetherian T j hj hb s hpr
      hmkImpl
  · intro T hV j hj S
    exact DivisorReduction.isSmoothDivisor_boundary_comap_isoObjZero T hV j hj S
  · intro T inst j hj s hpr hmkImpl t ht
    exact DivisorReduction.markedSequenceOfBlowupsSubset hres blowupPreservesNoetherian T j hj s hpr
      hmkImpl t ht
  · intro T inst j hj hb s hpr hmkImpl t ht
    exact DivisorReduction.markedSequenceOfBlowupsSubset_2 hres blowupPreservesNoetherian T j hj hb s
      hpr hmkImpl t ht
  · intro T hV
    exact DivisorReduction.one_le_mult_of_isAdmissible T hV
  · intro T hV hOB hbal j hj hpre hlowImpl inst s hpr hmkImpl t ht
    exact DivisorReduction.isSmoothDivisor_ker_embeddingIntoAmbient_of_eq_top hres blowupPreservesNoetherian T hV
      hOB hbal j hj hpre hlowImpl s hpr hmkImpl t ht
  · intro T hV hOB hbal j hj hNeInProof hb hlowImpl inst s hpr hmkImpl t ht
    exact DivisorReduction.isSmoothDivisor_ker_embeddingIntoAmbient hres blowupPreservesNoetherian
      orderAtComapOffExceptionalLocus T hV hOB j hj hb hlowImpl s hpr hmkImpl
      (fun t _ => DivisorReduction.embeddingIntoAmbientEqMarkedBlowup hres
        blowupPreservesNoetherian T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
        (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t) t ht
  · intro T inst j hj s hpr hmkImpl t
    exact DivisorReduction.markedSequenceOfBlowupsEqEmbedding_2 hres blowupPreservesNoetherian T j hj s hpr hmkImpl t
  · intro T inst j hj hb s hpr hmkImpl t
    exact DivisorReduction.markedSequenceOfBlowupsEqEmbedding hres blowupPreservesNoetherian T j hj hb s hpr hmkImpl t
  · intro X Y f inst I
    exact support_ker_comp_subset_support_ker I.subschemeι f
  · intro T hV j hj
    exact DivisorReduction.support_containedComponentsIdeal_subset_support_boundary T j hj

private theorem divisorReductionStepProperties_canonicalAlgorithmRules (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    DivisorReductionStepProperties hres blowupPreservesNoetherian :=
  (divisorReductionProperties_of_blowupPreservesNoetherian hres blowupPreservesNoetherian).toDivisorReductionStepProperties

theorem divisorReductionDivisorReduction (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    DivisorReduction.DivisorReductionHypotheses hres := by
  have polynomialPadicAlgCl_2 := divisorReductionStepProperties_canonicalAlgorithmRules hres
  have hfacts := polynomialPadicAlgCl_2.toDualDualConeConditionFreeRingData
  refine
    { trivial_of_coSupport_empty := ?_
      baseChange := smoothPullbackCompatibility_of_divisorReductionTermination hres hfacts
      smoothImpliesFlat := ⟨fun X Y f hf => by have := hf; infer_instance⟩
      degenerateTransversal := emptyPulledBackCenterCompatibility
      fieldBaseChangeCompatibility := fieldBaseChangeCompatibility_of_divisorReductionTermination hres hfacts
      boundaryReindexingInvariance := DivisorReduction.boundaryReindexingInvariance
      fieldLower := divisorRestrictionFieldBaseChange
      core := polynomialPadicAlgCl_2
      pushedBlowupSequenceProperties := pushedBlowupSequenceProperties_canonicalAlgorithmRules hres }
  intro L j T hV hj Y q h inst hq E' hV' hNeInProof hempty B' hB'
  exact DivisorReductionEmptyOrderLocus.divisorFamily_isPullbackSequenceOfBlowups_of_orderAtLeastLocus_empty hres L j T hV hj Y q h hq E' hV'
    hNeInProof hempty B' hB'

theorem divisorReductionTermination (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    DivisorReductionTerminationProperties hres blowupPreservesNoetherian :=
  (divisorReductionDivisorReduction hres).toDualDualConeConditionFreeRingData

theorem isMaxOrderReductionGtIsBoundary (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    ∀ (n : ℕ) (L O : PrincipalizationAssignment.{u}),
      IsMaxOrderReduction (fun d => d < n) L O →
      ∀ (j : ℕ),
        IsBoundaryDivisorReduction (fun d => d ≤ n) j ((canonicalAlgorithmRules hres).divisorFamily L j) L :=
  isBoundaryDivisorReduction_divisorFamily_canonicalAlgorithmRules hres (divisorReductionDivisorReduction hres)

theorem isMaxOrderReductionGtCanonical_3 (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    ∀ (n : ℕ) (L O : PrincipalizationAssignment.{u}),
      IsMaxOrderReduction (fun d => d < n) L O →
      IsBoundaryPositionInvariant (fun d => d ≤ n) fun j => (canonicalAlgorithmRules hres).divisorFamily L j :=
  isBoundaryPositionInvariant_divisorFamily_canonicalAlgorithmRules hres (divisorReductionDivisorReduction hres)

end FunctorialResolution
