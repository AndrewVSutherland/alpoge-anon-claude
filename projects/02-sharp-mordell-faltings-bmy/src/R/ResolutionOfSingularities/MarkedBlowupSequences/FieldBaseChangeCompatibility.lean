import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.RemoveIsoBlowups
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.BlowupSequences.IsoBlowupRemovalBaseChange
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceIsomorphism
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothPullbackCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorFamilyCenters
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothBaseChangeOnDivisor
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.AmbientBlowupSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.LowerBoundaryData
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

noncomputable abbrev fieldBaseChangeProjection (T : MarkedIdealWithBoundary.{u}) (K : Type u) [Field K]
    (f : T.base →+* K) :=
  CategoryTheory.Limits.pullback.fst T.objSpec (FunctorialResolution.specMapOfFieldHom T.base K f)

theorem get_eq_comap_fieldBaseChangeProjection (T : MarkedIdealWithBoundary.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData) (hjE : j < E'.length)
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChangeImpl K f).boundary) :
    E'.get ⟨j, hjE⟩ = (T.boundary.get ⟨j, hj⟩).comap (fieldBaseChangeProjection T K f) := by
  have hj' : j < (T.baseChangeImpl K f).boundary.length := by
    have h := congrArg List.length htake
    simp only [List.length_take] at h
    omega
  have h1 : E'.get ⟨j, hjE⟩ = (T.baseChangeImpl K f).boundary.get ⟨j, hj'⟩ :=
    get_eq_get_of_take_succ_eq E' (T.baseChangeImpl K f).boundary j htake hjE hj'
  have key : ∀ (hh :
      j < (List.map (fun D => D.comap (fieldBaseChangeProjection T K f)) T.boundary).length),
      (List.map (fun D => D.comap (fieldBaseChangeProjection T K f)) T.boundary)[j]'hh
        = (T.boundary[j]'hj).comap (fieldBaseChangeProjection T K f) := by
    intro hh
    simp
  exact h1.trans (key hj')

structure FieldBaseChangeCompatibility : Prop where
  coSupport_baseChange :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → ∀ (K : Type u) [Field K] (f : T.base →+* K)
      (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData) (m : ℕ),
      orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal m =
        (fieldBaseChangeProjection T K f) ⁻¹' orderAtLeastLocus T.ideal m
  flat_proj :
    ∀ (T : MarkedIdealWithBoundary.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (fieldBaseChangeProjection T K f)
  surjective_proj :
    ∀ (T : MarkedIdealWithBoundary.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (fieldBaseChangeProjection T K f)
  withBoundary_preIdeal :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissibleImpl → ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData),
      MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E' →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (hjE : j < E'.length),
        List.take (j + 1) E' = List.take (j + 1) (T.baseChangeImpl K f).boundary →
        ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl →
        DivisorReduction.containedComponentsIdeal ((T.baseChangeImpl K f).withBoundary E') j hjE =
          (DivisorReduction.containedComponentsIdeal T j hj).comap (fieldBaseChangeProjection T K f)

structure RestrictedPrincipalizationFieldBaseChange (n : ℕ) (L : PrincipalizationAssignment.{u}) (j : ℕ) : Prop where
  isStrictPullbackSeq_lowerTop :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hDimLeN : T.dim ≤ n) (hOrderAtLeMult : T.IsOrderBoundedByMult)
      (isBalancedLocallyOfFiniteType : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (orderAtLeastLocusIdeal : (orderAtLeastLocus T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData)
      (markedIdealWithBoundarySame_6 : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E')
      (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChangeImpl K f).boundary)
      (hV' : ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl)
      (hDimLeN_2 : ((T.baseChangeImpl K f).withBoundary E').dim ≤ n)
      (pullbackAlong_2 : ((T.baseChangeImpl K f).withBoundary E').IsOrderBoundedByMult)
      (pullbackAlong_3 : ((T.baseChangeImpl K f).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType)
      (hjE : j < E'.length)
      (orderAtLeastLocusPullbackAlong : (orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal T.mult).Nonempty)
      (hasStrictNormalCrossingsWith_6 : DivisorReduction.containedComponentsIdeal T j hj = ⊤)
      (containedComponentsIdealPullback : DivisorReduction.containedComponentsIdeal ((T.baseChangeImpl K f).withBoundary E') j hjE = ⊤),
      IsStrictPullbackBlowupSeq
        (DivisorReduction.divisorPullbackMap T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
          (DivisorReduction.lowerBoundaryWithoutBlowup T) (T.baseChangeImpl K f).scheme (fieldBaseChangeProjection T K f)
          (E'.get ⟨j, hjE⟩) (get_eq_comap_fieldBaseChangeProjection T j hj K f E' hjE htake))
        (L (DivisorReduction.restrictToDivisor ((T.baseChangeImpl K f).withBoundary E') j hjE)).toSequenceOfBlowups
        (L (DivisorReduction.restrictToDivisor T j hj)).toSequenceOfBlowups
  isStrictPullbackSeq_lowerPre :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hDimLeN : T.dim ≤ n) (hOrderAtLeMult : T.IsOrderBoundedByMult)
      (isBalancedLocallyOfFiniteType : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (orderAtLeastLocusIdeal : (orderAtLeastLocus T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData)
      (markedIdealWithBoundarySame_6 : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E')
      (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChangeImpl K f).boundary)
      (hV' : ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl)
      (hDimLeN_2 : ((T.baseChangeImpl K f).withBoundary E').dim ≤ n)
      (pullbackAlong_2 : ((T.baseChangeImpl K f).withBoundary E').IsOrderBoundedByMult)
      (pullbackAlong_3 : ((T.baseChangeImpl K f).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType)
      (hjE : j < E'.length)
      (orderAtLeastLocusPullbackAlong : (orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal T.mult).Nonempty)
      (hasStrictNormalCrossingsWith_6 : DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤)
      (containedComponentsIdealPullback : DivisorReduction.containedComponentsIdeal ((T.baseChangeImpl K f).withBoundary E') j hjE =
        (DivisorReduction.containedComponentsIdeal T j hj).comap (fieldBaseChangeProjection T K f)),
      IsStrictPullbackBlowupSeq
        (DivisorReduction.divisorPullbackMap T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
          (DivisorReduction.lowerBoundaryAfterBlowup T j hj) (T.baseChangeImpl K f).scheme
          (fieldBaseChangeProjection T K f) (E'.get ⟨j, hjE⟩)
          (get_eq_comap_fieldBaseChangeProjection T j hj K f E' hjE htake))
        (L (DivisorReduction.restrictTwistedToDivisor ((T.baseChangeImpl K f).withBoundary E') j hjE)).toSequenceOfBlowups
        (L (DivisorReduction.restrictTwistedToDivisor T j hj)).toSequenceOfBlowups

theorem divisorFamily_isStrictPullbackBlowupSeq_fieldBaseChange (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hbc : DivisorReduction.SmoothPullbackCompatibility.{u}) (hfbcImpl : FieldBaseChangeCompatibility.{u}) (n : ℕ)
    (L : PrincipalizationAssignment.{u}) (j : ℕ) (hlowImpl : RestrictedPrincipalizationFieldBaseChange n L j)
    (markedIdealWithBoundary_3 : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsOrderBoundedByMult → T.IsBalancedImpl hV.locallyOfFiniteType →
      orderAtLeastLocus T.ideal T.mult ≠ ∅ → DivisorReduction.DivisorReductionSeqEqAmbient hres L j T hV hj)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (hO : T.IsOrderBoundedByMult)
    (hbal : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData)
    (hBEImpl : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChangeImpl K f).boundary)
    (hV' : ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl)
    (hdim' : ((T.baseChangeImpl K f).withBoundary E').dim ≤ n)
    (hO' : ((T.baseChangeImpl K f).withBoundary E').IsOrderBoundedByMult)
    (hDB' : ((T.baseChangeImpl K f).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType)
    (hjE : j < E'.length) :
    IsStrictPullbackBlowupSeq (fieldBaseChangeProjection T K f)
      (((canonicalAlgorithmRules hres).divisorFamily L j ((T.baseChangeImpl K f).withBoundary E')).toSequenceOfBlowups)
      (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups) := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    DivisorReduction.isNoetherian_scheme_of_isAdmissible T hV
  have hNTb : AlgebraicGeometry.IsNoetherian ((T.baseChangeImpl K f).withBoundary E').scheme :=
    DivisorReduction.isNoetherian_scheme_of_isAdmissible _ hV'
  have : AlgebraicGeometry.IsNoetherian (T.baseChangeImpl K f).scheme := hNTb
  have : AlgebraicGeometry.IsNoetherian
      (CategoryTheory.Limits.pullback T.objSpec (specMapOfFieldHom T.base K f)) := hNTb
  have : AlgebraicGeometry.Flat (fieldBaseChangeProjection T K f) := hfbcImpl.flat_proj T K f
  have : AlgebraicGeometry.Flat
      (show (T.baseChangeImpl K f).scheme ⟶ T.scheme from fieldBaseChangeProjection T K f) :=
    hfbcImpl.flat_proj T K f
  have : AlgebraicGeometry.Flat
      (show ((T.baseChangeImpl K f).withBoundary E').scheme ⟶ T.scheme from
        fieldBaseChangeProjection T K f) := hfbcImpl.flat_proj T K f
  have hsurj0 : AlgebraicGeometry.Surjective (fieldBaseChangeProjection T K f) :=
    hfbcImpl.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show (T.baseChangeImpl K f).scheme ⟶ T.scheme from fieldBaseChangeProjection T K f) :=
    hfbcImpl.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show ((T.baseChangeImpl K f).withBoundary E').scheme ⟶ T.scheme from
        fieldBaseChangeProjection T K f) := hfbcImpl.surjective_proj T K f
  have hmult : ((T.baseChangeImpl K f).withBoundary E').mult = T.mult := by
    rw [MarkedIdealWithBoundary.withBoundary_mult, MarkedIdealWithBoundary.baseChange_mult]
  have hcsEq : orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal T.mult =
      (fieldBaseChangeProjection T K f) ⁻¹' orderAtLeastLocus T.ideal T.mult :=
    hfbcImpl.coSupport_baseChange T hV K f E' T.mult
  by_cases hcs : orderAtLeastLocus T.ideal T.mult = ∅
  · have hcs'' : orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal
        ((T.baseChangeImpl K f).withBoundary E').mult = ∅ := by
      rw [hmult, hcsEq, hcs]
      exact Set.preimage_empty
    exact IsStrictPullbackBlowupSeq.of_length_zeroImpl _ _ _
      (divisorFamily_canonicalAlgorithmRules_length_eq_zero hres n L j _ hV' hdim' hO' hDB' hjE hcs'')
      (divisorFamily_canonicalAlgorithmRules_length_eq_zero hres n L j T hV hdim hO hbal hj hcs)
  · have hcsne : (orderAtLeastLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hcs
    have hcsne' : (orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal T.mult).Nonempty := by
      rw [hcsEq]
      exact hcsne.preimage hsurj0.surj
    have hcs' : orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal
        ((T.baseChangeImpl K f).withBoundary E').mult ≠ ∅ := by
      rw [hmult]
      exact Set.nonempty_iff_ne_empty.1 hcsne'
    have hpre : DivisorReduction.containedComponentsIdeal ((T.baseChangeImpl K f).withBoundary E') j hjE =
        (DivisorReduction.containedComponentsIdeal T j hj).comap (fieldBaseChangeProjection T K f) :=
      hfbcImpl.withBoundary_preIdeal T hV K f E' hBEImpl j hj hjE htake hV'
    rw [divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq hres L j ((T.baseChangeImpl K f).withBoundary E'),
      divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq hres L j T]
    rcases DivisorReduction.divisorReductionSeq_eq_ambientBlowupSeq_or_prepend hres hfacts L j T hV hj hO hbal hcs with
      ⟨hZImpl, hpr, hmk0, heq⟩ | ⟨hZImpl, hb, hpr, hmk0, heq⟩
    · have hZ' : DivisorReduction.containedComponentsIdeal ((T.baseChangeImpl K f).withBoundary E') j hjE = ⊤ := by
        rw [hpre, hZImpl]
        simp
        rfl
      rcases DivisorReduction.divisorReductionSeq_eq_ambientBlowupSeq_or_prepend hres hfacts L j ((T.baseChangeImpl K f).withBoundary E')
          hV' hjE hO' hDB' hcs' with ⟨-, hpr2, hmk2, heq2⟩ | ⟨hZ2, -⟩
      · have hlowerImpl := hlowImpl.isStrictPullbackSeq_lowerTop T hV hdim hO hbal hj hcsne K f E' hBEImpl
          htake hV' hdim' hO' hDB' hjE hcsne' hZImpl hZ'
        have hlower2 := IsStrictPullbackBlowupSeq.ofMarkedSequence
          (DivisorReduction.divisorPullbackMap T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
            (DivisorReduction.lowerBoundaryWithoutBlowup T) (T.baseChangeImpl K f).scheme
            (fieldBaseChangeProjection T K f) (E'.get ⟨j, hjE⟩)
            (get_eq_comap_fieldBaseChangeProjection T j hj K f E' hjE htake))
          (L (DivisorReduction.restrictToDivisor ((T.baseChangeImpl K f).withBoundary E') j hjE))
          (L (DivisorReduction.restrictToDivisor T j hj)) hlowerImpl
        rw [heq hmk0, heq2 hmk2, BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
          BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups]
        exact hfacts.isStrictPullbackSeq_ambientTower T.scheme (T.baseChangeImpl K f).scheme
          (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι
          (fieldBaseChangeProjection T K f)
          (DivisorReduction.divisorPullbackMap T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
            (DivisorReduction.lowerBoundaryWithoutBlowup T) (T.baseChangeImpl K f).scheme
            (fieldBaseChangeProjection T K f) (E'.get ⟨j, hjE⟩)
            (get_eq_comap_fieldBaseChangeProjection T j hj K f E' hjE htake))
          ((DivisorReduction.isPullback_divisorPullbackMap hbc T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
            (DivisorReduction.lowerBoundaryWithoutBlowup T) (T.baseChangeImpl K f).scheme
            (fieldBaseChangeProjection T K f) (E'.get ⟨j, hjE⟩)
            (get_eq_comap_fieldBaseChangeProjection T j hj K f E' hjE htake)).flip)
          (MarkedBlowupSequenceData.ofMarkedSequence (L (DivisorReduction.restrictToDivisor T j hj))).toBlowupSequenceData
          (MarkedBlowupSequenceData.ofMarkedSequence
            (L (DivisorReduction.restrictToDivisor ((T.baseChangeImpl K f).withBoundary E') j hjE))).toBlowupSequenceData
          hpr hpr2 hlower2
      · exact absurd hZ' hZ2
    · have hZ' : DivisorReduction.containedComponentsIdeal ((T.baseChangeImpl K f).withBoundary E') j hjE ≠ ⊤ := by
        rw [hpre]
        exact DivisorReduction.comap_ne_top_of_surjective hbc (fieldBaseChangeProjection T K f)
          (DivisorReduction.containedComponentsIdeal T j hj) hZImpl
      rcases DivisorReduction.divisorReductionSeq_eq_ambientBlowupSeq_or_prepend hres hfacts L j ((T.baseChangeImpl K f).withBoundary E')
          hV' hjE hO' hDB' hcs' with ⟨hZ2, -⟩ | ⟨-, hb2, hpr2, hmk2, heq2⟩
      · exact absurd hZ2 hZ'
      · have hlowerImpl := hlowImpl.isStrictPullbackSeq_lowerPre T hV hdim hO hbal hj hcsne K f E' hBEImpl
          htake hV' hdim' hO' hDB' hjE hcsne' hZImpl hpre
        have hlower2 := IsStrictPullbackBlowupSeq.ofMarkedSequence
          (DivisorReduction.divisorPullbackMap T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
            (DivisorReduction.lowerBoundaryAfterBlowup T j hj) (T.baseChangeImpl K f).scheme
            (fieldBaseChangeProjection T K f) (E'.get ⟨j, hjE⟩)
            (get_eq_comap_fieldBaseChangeProjection T j hj K f E' hjE htake))
          (L (DivisorReduction.restrictTwistedToDivisor ((T.baseChangeImpl K f).withBoundary E') j hjE))
          (L (DivisorReduction.restrictTwistedToDivisor T j hj)) hlowerImpl
        have key : IsStrictPullbackBlowupSeq (fieldBaseChangeProjection T K f)
            (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian
              ((T.baseChangeImpl K f).withBoundary E') j hjE
              (DivisorReduction.lowerIdealAfterBlowup ((T.baseChangeImpl K f).withBoundary E') j hjE)
              (DivisorReduction.lowerBoundaryAfterBlowup ((T.baseChangeImpl K f).withBoundary E') j hjE)
              (L (DivisorReduction.restrictTwistedToDivisor ((T.baseChangeImpl K f).withBoundary E') j hjE))
              hpr2).toSequenceOfBlowupsAux
            (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
              (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj)
              (L (DivisorReduction.restrictTwistedToDivisor T j hj)) hpr).toSequenceOfBlowupsAux :=
          hfacts.isStrictPullbackSeq_ambientTower T.scheme (T.baseChangeImpl K f).scheme
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι
            (fieldBaseChangeProjection T K f)
            (DivisorReduction.divisorPullbackMap T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
              (DivisorReduction.lowerBoundaryAfterBlowup T j hj) (T.baseChangeImpl K f).scheme
              (fieldBaseChangeProjection T K f) (E'.get ⟨j, hjE⟩)
              (get_eq_comap_fieldBaseChangeProjection T j hj K f E' hjE htake))
            ((DivisorReduction.isPullback_divisorPullbackMap hbc T j hj
              (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj)
              (T.baseChangeImpl K f).scheme (fieldBaseChangeProjection T K f) (E'.get ⟨j, hjE⟩)
              (get_eq_comap_fieldBaseChangeProjection T j hj K f E' hjE htake)).flip)
            (MarkedBlowupSequenceData.ofMarkedSequence (L (DivisorReduction.restrictTwistedToDivisor T j hj))).toBlowupSequenceData
            (MarkedBlowupSequenceData.ofMarkedSequence
              (L (DivisorReduction.restrictTwistedToDivisor ((T.baseChangeImpl K f).withBoundary E') j
                hjE))).toBlowupSequenceData
            hpr hpr2 hlower2
        have hb2' : IsBlowupAlongIdealSheaf (𝟙 ((T.baseChangeImpl K f).withBoundary E').scheme)
            (DivisorReduction.containedComponentsIdeal ((T.baseChangeImpl K f).withBoundary E') j hjE) := hb2
        rw [hpre] at hb2'
        rw [heq hmk0, heq2 hmk2, BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
          BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
          BlowupSequenceData.prepend_toSequenceOfBlowups_congr hpre hb2 hb2'
            (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian
              ((T.baseChangeImpl K f).withBoundary E') j hjE
              (DivisorReduction.lowerIdealAfterBlowup ((T.baseChangeImpl K f).withBoundary E') j hjE)
              (DivisorReduction.lowerBoundaryAfterBlowup ((T.baseChangeImpl K f).withBoundary E') j hjE)
              (L (DivisorReduction.restrictTwistedToDivisor ((T.baseChangeImpl K f).withBoundary E') j hjE)) hpr2)]
        exact key.prependImpl (DivisorReduction.containedComponentsIdeal T j hj) hb hb2'

theorem divisorFamily_isPullbackSequenceOfBlowups_fieldBaseChange (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hbc : DivisorReduction.SmoothPullbackCompatibility.{u}) (hfbcImpl : FieldBaseChangeCompatibility.{u}) (n : ℕ)
    (L : PrincipalizationAssignment.{u}) (j : ℕ) (hlowImpl : RestrictedPrincipalizationFieldBaseChange n L j)
    (hshapeImpl : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsOrderBoundedByMult → T.IsBalancedImpl hV.locallyOfFiniteType →
      orderAtLeastLocus T.ideal T.mult ≠ ∅ → DivisorReduction.DivisorReductionSeqEqAmbient hres L j T hV hj)
    (hcenters : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl), T.dim ≤ n → T.IsOrderBoundedByMult →
      T.IsBalancedImpl hV.locallyOfFiniteType → j < T.boundary.length →
      ∀ i, i < ((canonicalAlgorithmRules hres).divisorFamily L j T).length →
        ((((canonicalAlgorithmRules hres).divisorFamily L j T).center i).support.carrier).Nonempty)
    (hprune : ∀ (Y : Scheme.{u}) (s : SequenceOfBlowups Y),
      (∀ i, i < s.length → s.center i ≠ ⊤) → s.withoutIsoBlowups.IsomorphicImpl_2 s)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (hO : T.IsOrderBoundedByMult)
    (hbal : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData)
    (hBEImpl : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.baseChangeImpl K f).boundary)
    (hV' : ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl)
    (hdim' : ((T.baseChangeImpl K f).withBoundary E').dim ≤ n)
    (hO' : ((T.baseChangeImpl K f).withBoundary E').IsOrderBoundedByMult)
    (hDB' : ((T.baseChangeImpl K f).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType)
    (hjE : j < E'.length) :
    IsPullbackBlowupSequence (fieldBaseChangeProjection T K f)
      (((canonicalAlgorithmRules hres).divisorFamily L j ((T.baseChangeImpl K f).withBoundary E')).toSequenceOfBlowups)
      (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups) := by
  have hstrict := divisorFamily_isStrictPullbackBlowupSeq_fieldBaseChange hres hfacts hbc hfbcImpl n L j hlowImpl hshapeImpl
    T hV hdim hO hbal hj K f E' hBEImpl htake hV' hdim' hO' hDB' hjE
  refine hstrict.isPullbackSequenceOfBlowups_withoutIsoBlowups.of_isomorphic ?_
  refine hprune _ _ ?_
  intro i hi
  exact (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
    (hcenters ((T.baseChangeImpl K f).withBoundary E') hV' hdim' hO' hDB' hjE i hi)

end FunctorialResolution
