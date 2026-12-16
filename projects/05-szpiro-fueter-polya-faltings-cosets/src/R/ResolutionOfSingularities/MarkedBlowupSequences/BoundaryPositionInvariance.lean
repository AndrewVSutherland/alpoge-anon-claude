import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothPullbackCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorFamilyCenters
import R.ResolutionOfSingularities.MarkedBlowupSequences.BoundaryReindexing
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothBaseChangeOnDivisor
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientBlowupSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.LowerBoundaryData
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MarkedBlowupSequences.Prepend
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

theorem isStrictPullbackBlowupSeq_id_divisorFamily_of_get_eq
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hbc : DivisorReduction.SmoothPullbackCompatibility.{u}) (hsh : DivisorReduction.BoundaryReindexingInvariance.{u})
    (n : ℕ) (L O : PrincipalizationAssignment.{u}) (hL : IsMaxOrderReduction (fun d => d < n) L O)
    (hshapeImpl : ∀ (j : ℕ) (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsOrderBoundedByMult → T.IsBalancedImpl hV.locallyOfFiniteType →
      (orderAtLeastLocus T.ideal T.mult).Nonempty → DivisorReduction.DivisorReductionSeqEqAmbient hres L j T hV hj)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (hO : T.IsOrderBoundedByMult)
    (hbal : T.IsBalancedImpl hV.locallyOfFiniteType) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (hBEImpl : MarkedIdealWithBoundary.SameNontrivialBoundary (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.withBoundary L₁).IsAdmissibleImpl) (hV₂ : (T.withBoundary L₂).IsAdmissibleImpl) :
    IsStrictPullbackBlowupSeq (𝟙 T.scheme)
      (((canonicalAlgorithmRules hres).divisorFamily L j₂ (T.withBoundary L₂)).toSequenceOfBlowups)
      (((canonicalAlgorithmRules hres).divisorFamily L j₁ (T.withBoundary L₁)).toSequenceOfBlowups) := by
  classical
  by_cases hcs : (orderAtLeastLocus T.ideal T.mult).Nonempty
  · have hN : AlgebraicGeometry.IsNoetherian T.scheme :=
      DivisorReduction.isNoetherian_scheme_of_isAdmissible T hV
    have hN₁ : AlgebraicGeometry.IsNoetherian (T.withBoundary L₁).scheme :=
      DivisorReduction.isNoetherian_scheme_of_isAdmissible _ hV₁
    have hN₂ : AlgebraicGeometry.IsNoetherian (T.withBoundary L₂).scheme :=
      DivisorReduction.isNoetherian_scheme_of_isAdmissible _ hV₂
    have hflatImpl : AlgebraicGeometry.Flat (𝟙 T.scheme) := inferInstance
    have hWithBoundaryIdentity_2 : j₁ < (T.withBoundary L₁).boundary.length := hj₁
    have hWithBoundaryIdentity : j₂ < (T.withBoundary L₂).boundary.length := hj₂
    have hpre : DivisorReduction.containedComponentsIdeal (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2 =
        DivisorReduction.containedComponentsIdeal (T.withBoundary L₂) j₂ hWithBoundaryIdentity :=
      DivisorReduction.containedComponentsIdeal_withBoundary_congr T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    have hs₁ : _ ∨ _ := hshapeImpl j₁ (T.withBoundary L₁) hV₁ hWithBoundaryIdentity_2 hdim hO hbal hcs
    have hs₂ : _ ∨ _ := hshapeImpl j₂ (T.withBoundary L₂) hV₂ hWithBoundaryIdentity hdim hO hbal hcs
    simp only [divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq]
    rcases hs₁ with ⟨dependsOnInProof_15, hElimBound, hScheme_10, he₁⟩ | ⟨dependsOnInProof_15, hb₁, hElimBound, hScheme_10, he₁⟩
    · rcases hs₂ with ⟨hZNotMemLattice, hMonoIdentity_19, hScheme_11, he₂⟩ | ⟨hZNotMemLattice, hb₂, hMonoIdentity_19, hScheme_11, he₂⟩
      · have hstepImpl : IsStrictPullbackBlowupSeq (𝟙 T.scheme)
            (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian (T.withBoundary L₂) j₂ hWithBoundaryIdentity
              (DivisorReduction.lowerIdealWithoutBlowup (T.withBoundary L₂))
              (DivisorReduction.lowerBoundaryWithoutBlowup (T.withBoundary L₂))
              (L (DivisorReduction.restrictToDivisor (T.withBoundary L₂) j₂ hWithBoundaryIdentity)) hMonoIdentity_19).toSequenceOfBlowupsAux
            (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2
              (DivisorReduction.lowerIdealWithoutBlowup (T.withBoundary L₁))
              (DivisorReduction.lowerBoundaryWithoutBlowup (T.withBoundary L₁))
              (L (DivisorReduction.restrictToDivisor (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2)) hElimBound).toSequenceOfBlowupsAux :=
          hfacts.isStrictPullbackSeq_ambientTower T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((DivisorReduction.isPullback_divisorPullbackMap hbc (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2
              (DivisorReduction.lowerIdealWithoutBlowup (T.withBoundary L₁))
              (DivisorReduction.lowerBoundaryWithoutBlowup (T.withBoundary L₁)) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (get_eq_comap_id L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ hElimBound hMonoIdentity_19
            (IsStrictPullbackBlowupSeq.ofMarkedSequence
              (A := DivisorReduction.restrictToDivisor (T.withBoundary L₂) j₂ hWithBoundaryIdentity)
              (B := DivisorReduction.restrictToDivisor (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2) _ _ _
              (DivisorReduction.isStrictPullbackBlowupSeq_restrictToDivisor_of_get_eq_of_eq_top hres hfacts n L O hL hbc hsh
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBEImpl hV₁ hdim hO hbal hcs hV₂ hdim hO hbal hcs dependsOnInProof_15))
        rw [he₁, he₂]
        simp only [BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups]
        exact hstepImpl
      · exact absurd (hpre.symm.trans dependsOnInProof_15) hZNotMemLattice
    · rcases hs₂ with ⟨hZNotMemLattice, hMonoIdentity_19, hScheme_11, he₂⟩ | ⟨hZNotMemLattice, hb₂, hMonoIdentity_19, hScheme_11, he₂⟩
      · exact absurd (hpre.trans hZNotMemLattice) dependsOnInProof_15
      · have hcomap : (DivisorReduction.containedComponentsIdeal (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2).comap
            (𝟙 (T.withBoundary L₁).scheme) =
            DivisorReduction.containedComponentsIdeal (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2 := by
          rw [Scheme.IdealSheafData.comap_id]
        have hZZ : DivisorReduction.containedComponentsIdeal (T.withBoundary L₂) j₂ hWithBoundaryIdentity =
            (DivisorReduction.containedComponentsIdeal (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2).comap
              (𝟙 (T.withBoundary L₁).scheme) := hpre.symm.trans hcomap.symm
        have hAddEqLeMaxRight : IsBlowupAlongIdealSheaf (𝟙 (T.withBoundary L₁).scheme)
            ((DivisorReduction.containedComponentsIdeal (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2).comap
              (𝟙 (T.withBoundary L₁).scheme)) := by
          rw [hcomap]
          exact hb₁
        have hstepImpl : IsStrictPullbackBlowupSeq (𝟙 T.scheme)
            (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian (T.withBoundary L₂) j₂ hWithBoundaryIdentity
              (DivisorReduction.lowerIdealAfterBlowup (T.withBoundary L₂) j₂ hWithBoundaryIdentity)
              (DivisorReduction.lowerBoundaryAfterBlowup (T.withBoundary L₂) j₂ hWithBoundaryIdentity)
              (L (DivisorReduction.restrictTwistedToDivisor (T.withBoundary L₂) j₂ hWithBoundaryIdentity)) hMonoIdentity_19).toSequenceOfBlowupsAux
            (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2
              (DivisorReduction.lowerIdealAfterBlowup (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2)
              (DivisorReduction.lowerBoundaryAfterBlowup (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2)
              (L (DivisorReduction.restrictTwistedToDivisor (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2)) hElimBound).toSequenceOfBlowupsAux :=
          hfacts.isStrictPullbackSeq_ambientTower T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((DivisorReduction.isPullback_divisorPullbackMap hbc (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2
              (DivisorReduction.lowerIdealAfterBlowup (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2)
              (DivisorReduction.lowerBoundaryAfterBlowup (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (get_eq_comap_id L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ hElimBound hMonoIdentity_19
            (IsStrictPullbackBlowupSeq.ofMarkedSequence
              (A := DivisorReduction.restrictTwistedToDivisor (T.withBoundary L₂) j₂ hWithBoundaryIdentity)
              (B := DivisorReduction.restrictTwistedToDivisor (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2) _ _ _
              (DivisorReduction.isStrictPullbackBlowupSeq_restrictTwistedToDivisor_of_get_eq hres hfacts n L O hL hbc hsh
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBEImpl hV₁ hdim hO hbal hcs hV₂ hdim hO hbal hcs dependsOnInProof_15))
        have hfin : IsStrictPullbackBlowupSeq (𝟙 T.scheme)
            (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal (T.withBoundary L₂) j₂ hWithBoundaryIdentity) hb₂
              (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian (T.withBoundary L₂) j₂
                hWithBoundaryIdentity (DivisorReduction.lowerIdealAfterBlowup (T.withBoundary L₂) j₂ hWithBoundaryIdentity)
                (DivisorReduction.lowerBoundaryAfterBlowup (T.withBoundary L₂) j₂ hWithBoundaryIdentity)
                (L (DivisorReduction.restrictTwistedToDivisor (T.withBoundary L₂) j₂ hWithBoundaryIdentity)) hMonoIdentity_19)).toSequenceOfBlowupsAux
            (BlowupSequenceData.prependImpl (DivisorReduction.containedComponentsIdeal (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2) hb₁
              (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian (T.withBoundary L₁) j₁
                hWithBoundaryIdentity_2 (DivisorReduction.lowerIdealAfterBlowup (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2)
                (DivisorReduction.lowerBoundaryAfterBlowup (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2)
                (L (DivisorReduction.restrictTwistedToDivisor (T.withBoundary L₁) j₁ hWithBoundaryIdentity_2)) hElimBound)).toSequenceOfBlowupsAux := by
          rw [BlowupSequenceData.prepend_toSequenceOfBlowups_congr hZZ hb₂ hAddEqLeMaxRight
            (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian (T.withBoundary L₂) j₂ hWithBoundaryIdentity
              (DivisorReduction.lowerIdealAfterBlowup (T.withBoundary L₂) j₂ hWithBoundaryIdentity)
              (DivisorReduction.lowerBoundaryAfterBlowup (T.withBoundary L₂) j₂ hWithBoundaryIdentity)
              (L (DivisorReduction.restrictTwistedToDivisor (T.withBoundary L₂) j₂ hWithBoundaryIdentity)) hMonoIdentity_19)]
          exact IsStrictPullbackBlowupSeq.prependImpl hstepImpl _ hb₁ hAddEqLeMaxRight
        rw [he₁, he₂]
        simp only [BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups]
        exact hfin
  · have hcs0 : orderAtLeastLocus T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    exact IsStrictPullbackBlowupSeq.of_length_zeroImpl _ _ _
      (divisorFamily_canonicalAlgorithmRules_length_eq_zero hres n L j₂ (T.withBoundary L₂) hV₂ hdim hO hbal
        hj₂ hcs0)
      (divisorFamily_canonicalAlgorithmRules_length_eq_zero hres n L j₁ (T.withBoundary L₁) hV₁ hdim hO hbal
        hj₁ hcs0)

theorem strictBoundaryReindexingInvariance_of_divisorReductionSeqEqAmbient
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hbc : DivisorReduction.SmoothPullbackCompatibility.{u}) (hsh : DivisorReduction.BoundaryReindexingInvariance.{u})
    (n : ℕ) (L O : PrincipalizationAssignment.{u}) (hL : IsMaxOrderReduction (fun d => d < n) L O)
    (hshapeImpl : ∀ (j : ℕ) (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsOrderBoundedByMult → T.IsBalancedImpl hV.locallyOfFiniteType →
      (orderAtLeastLocus T.ideal T.mult).Nonempty → DivisorReduction.DivisorReductionSeqEqAmbient hres L j T hV hj) :
    DivisorReduction.StrictBoundaryReindexingInvariance hres n L :=
  ⟨fun T hV hdim hO hbal L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBEImpl hV₁ hV₂ =>
    isStrictPullbackBlowupSeq_id_divisorFamily_of_get_eq hres hfacts hbc hsh n L O hL hshapeImpl T hV hdim hO hbal
      L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBEImpl hV₁ hV₂⟩

theorem isBoundaryPositionInvariant_divisorFamily_of_divisorReductionSeqEqAmbient
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hbc : DivisorReduction.SmoothPullbackCompatibility.{u}) (hsh : DivisorReduction.BoundaryReindexingInvariance.{u})
    (n : ℕ) (L O : PrincipalizationAssignment.{u}) (hL : IsMaxOrderReduction (fun d => d < n) L O)
    (hshapeImpl : ∀ (j : ℕ) (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsOrderBoundedByMult → T.IsBalancedImpl hV.locallyOfFiniteType →
      (orderAtLeastLocus T.ideal T.mult).Nonempty → DivisorReduction.DivisorReductionSeqEqAmbient hres L j T hV hj) :
    IsBoundaryPositionInvariant (fun d => d ≤ n) fun j => (canonicalAlgorithmRules hres).divisorFamily L j :=
  DivisorReduction.isBoundaryPositionInvariant_divisorFamily hres n L
    (strictBoundaryReindexingInvariance_of_divisorReductionSeqEqAmbient hres hfacts hbc hsh n L O hL hshapeImpl)

end FunctorialResolution

end
