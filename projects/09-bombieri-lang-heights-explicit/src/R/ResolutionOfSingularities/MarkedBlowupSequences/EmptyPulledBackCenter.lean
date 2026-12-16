import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothPullbackCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorFamilyCenters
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

namespace DivisorReduction

structure EmptyPulledBackCenterCompatibility : Prop where
  lowerIdealAfterBlowupEqLowerIdeal :
    ∀ (T : MarkedIdealWithBoundary.{u}) (_hV : T.IsAdmissibleImpl) (hOrderAtLeMult : T.IsOrderBoundedByMult) (j : ℕ)
      (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (containedComponentsIdeal T j hj).comap h = ⊤ →
      (lowerIdealAfterBlowup T j hj).comap h = (lowerIdealWithoutBlowup T).comap h
  markedIdealWithBoundaryGtComap :
    ∀ (T : MarkedIdealWithBoundary.{u}) (_hV : T.IsAdmissibleImpl) (j : ℕ) (hj : j < T.boundary.length)
      (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (containedComponentsIdeal T j hj).comap h = ⊤ →
      MarkedIdealWithBoundary.SameNontrivialBoundary
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((lowerBoundaryAfterBlowup T j hj).eraseIdx j)))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((lowerBoundaryWithoutBlowup T).eraseIdx j)))

structure IsPullbackSeqOfEmptyBlowupSeq (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (L : PrincipalizationAssignment.{u}) (j : ℕ) : Prop where
  isPullbackSeq_of_coSupport_empty :
    ∀ (T : MarkedIdealWithBoundary.{u}) (_hV : T.IsAdmissibleImpl) (_hj : j < T.boundary.length) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.objSpec = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl →
        (orderAtLeastLocus T.ideal T.mult).Nonempty →
        orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ →
        ∀ (B' : SequenceOfBlowups Y), B'.length = 0 →
          IsPullbackBlowupSequence h B' (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups)
  isPullbackBlowupSequence_2 :
    ∀ (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : SequenceOfBlowups X') (B : SequenceOfBlowups X),
      B'.length = 0 → B.length = 0 → IsPullbackBlowupSequence φ B' B
  isPullbackSeq_ofMarkedSeq :
    ∀ (A B : MarkedIdealWithBoundary.{u}) (φ : A.scheme ⟶ B.scheme) (sAImpl : A.SequenceOfBlowups_2) (sBImpl : B.SequenceOfBlowups_2),
      IsPullbackBlowupSequence φ sAImpl.toSequenceOfBlowups sBImpl.toSequenceOfBlowups →
      IsPullbackBlowupSequence φ (MarkedBlowupSequenceData.ofMarkedSequence sAImpl).toBlowupSequenceData.toSequenceOfBlowupsAux
        (MarkedBlowupSequenceData.ofMarkedSequence sBImpl).toBlowupSequenceData.toSequenceOfBlowupsAux

structure RestrictedPrincipalizationSmoothPullback (n : ℕ) (L : PrincipalizationAssignment.{u}) (j : ℕ) : Prop where
  isPullbackSeq_lowerMixed :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hDimLeN : T.dim ≤ n) (hOrderAtLeMult : T.IsOrderBoundedByMult)
      (isBalancedLocallyOfFiniteType : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (orderAtLeastLocusIdeal : (orderAtLeastLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
      (_hq : h ≫ T.objSpec = q) (E' : List Y.IdealSheafData)
      (markedIdealWithBoundarySame_6 : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E')
      (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
      (hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl)
      (hDimLeN_2 : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
      (pullbackAlong_2 : ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult)
      (pullbackAlong_3 : ((T.pullbackAlong Y q h).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType)
      (hjE : j < E'.length)
      (orderAtLeastLocusPullbackAlong : (orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
      (hasStrictNormalCrossingsWith_6 : containedComponentsIdeal T j hj ≠ ⊤)
      (containedComponentsIdeal_3 : (containedComponentsIdeal T j hj).comap h = ⊤)
      (containedComponentsIdealPullback : containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = ⊤),
      IsPullbackBlowupSequence
        (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
          (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
        (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toSequenceOfBlowups
        (L (restrictTwistedToDivisor T j hj)).toSequenceOfBlowups
  isPullbackSeq_lowerTop :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hDimLeN : T.dim ≤ n) (hOrderAtLeMult : T.IsOrderBoundedByMult)
      (isBalancedLocallyOfFiniteType : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (orderAtLeastLocusIdeal : (orderAtLeastLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
      (_hq : h ≫ T.objSpec = q) (E' : List Y.IdealSheafData)
      (markedIdealWithBoundarySame_6 : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E')
      (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
      (hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl)
      (hDimLeN_2 : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
      (pullbackAlong_2 : ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult)
      (pullbackAlong_3 : ((T.pullbackAlong Y q h).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType)
      (hjE : j < E'.length)
      (orderAtLeastLocusPullbackAlong : (orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
      (hasStrictNormalCrossingsWith_6 : containedComponentsIdeal T j hj = ⊤)
      (containedComponentsIdealPullback : containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE = ⊤),
      IsPullbackBlowupSequence
        (divisorPullbackMap T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) Y h (E'.get ⟨j, hjE⟩)
          (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
        (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toSequenceOfBlowups
        (L (restrictToDivisor T j hj)).toSequenceOfBlowups
  isPullbackSeq_lowerPre :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hDimLeN : T.dim ≤ n) (hOrderAtLeMult : T.IsOrderBoundedByMult)
      (isBalancedLocallyOfFiniteType : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (orderAtLeastLocusIdeal : (orderAtLeastLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
      (_hq : h ≫ T.objSpec = q) (E' : List Y.IdealSheafData)
      (markedIdealWithBoundarySame_6 : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E')
      (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
      (hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl)
      (hDimLeN_2 : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
      (pullbackAlong_2 : ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult)
      (pullbackAlong_3 : ((T.pullbackAlong Y q h).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType)
      (hjE : j < E'.length)
      (orderAtLeastLocusPullbackAlong : (orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
      (hasStrictNormalCrossingsWith_6 : containedComponentsIdeal T j hj ≠ ⊤)
      (containedComponentsIdeal_3 : (containedComponentsIdeal T j hj).comap h ≠ ⊤)
      (containedComponentsIdealPullback : containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE =
        (containedComponentsIdeal T j hj).comap h),
      IsPullbackBlowupSequence
        (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
          (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
        (L (restrictTwistedToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toSequenceOfBlowups
        (L (restrictTwistedToDivisor T j hj)).toSequenceOfBlowups

theorem divisorFamily_isPullbackBlowupSequence (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hbc : SmoothPullbackCompatibility.{u}) (hsfImpl : FlatOfSmooth.{u}) (n : ℕ) (L : PrincipalizationAssignment.{u})
    (j : ℕ) (hdel : IsPullbackSeqOfEmptyBlowupSeq hres L j)
    (hlowImpl : RestrictedPrincipalizationSmoothPullback n L j)
    (hshapeImpl : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsOrderBoundedByMult → T.IsBalancedImpl hV.locallyOfFiniteType →
      (orderAtLeastLocus T.ideal T.mult).Nonempty → DivisorReductionSeqEqAmbient hres L j T hV hj)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (hO : T.IsOrderBoundedByMult)
    (hbal : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.objSpec = q) (E' : List Y.IdealSheafData)
    (hBEImpl : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl)
    (hdim' : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hO' : ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult)
    (hDB' : ((T.pullbackAlong Y q h).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType)
    (hjE : j < E'.length) :
    IsPullbackBlowupSequence h
      (((canonicalAlgorithmRules hres).divisorFamily L j
        ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups)
      (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups) := by
  classical
  have hmult : ((T.pullbackAlong Y q h).withBoundary E').mult = T.mult := rfl
  by_cases hcs : (orderAtLeastLocus T.ideal T.mult).Nonempty
  · by_cases hcs' : (orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty
    · have hZeq : containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE
          = (containedComponentsIdeal T j hj).comap h :=
        hbc.preIdeal_comap T hV Y q h hq E' hBEImpl j hj hjE htake hV'
      have hAlgebraicGeometryEqIsNoetherian : AlgebraicGeometry.IsNoetherian T.scheme := isNoetherian_scheme_of_isAdmissible T hV
      have hAlgebraicGeometryIdentity_11 : AlgebraicGeometry.IsNoetherian Y :=
        isNoetherian_scheme_of_isAdmissible ((T.pullbackAlong Y q h).withBoundary E') hV'
      have hAlgebraicGeometryEqFlatOfSmooth : AlgebraicGeometry.Flat h := hsfImpl.flat_of_smooth T.scheme Y h inferInstance
      rw [divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq hres L j T,
        divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq hres L j ((T.pullbackAlong Y q h).withBoundary E')]
      rcases hshapeImpl T hV hj hdim hO hbal hcs with ⟨hZImpl, hpr, hmkImpl, heq⟩ | ⟨hZImpl, hb, hpr, hmkImpl, heq⟩
      · rcases hshapeImpl ((T.pullbackAlong Y q h).withBoundary E') hV' hjE hdim' hO' hDB' hcs' with
          ⟨hZ', hpr', hmk', heq'⟩ | ⟨hZ', hb', hpr', hmk', heq'⟩
        · rw [heq, heq', BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
            BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups]
          exact hfacts.isPullbackSeq_ambientTower T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
            (divisorPullbackMap T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) Y h (E'.get ⟨j, hjE⟩)
              (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
            ((isPullback_divisorPullbackMap hbc T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) Y h
              (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake)).flip)
            (MarkedBlowupSequenceData.ofMarkedSequence (L (restrictToDivisor T j hj))).toBlowupSequenceData
            (MarkedBlowupSequenceData.ofMarkedSequence
              (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupSequenceData
            hpr hpr'
            (hdel.isPullbackSeq_ofMarkedSeq
              (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE) (restrictToDivisor T j hj)
              (divisorPullbackMap T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) Y h (E'.get ⟨j, hjE⟩)
                (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
              (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))
              (L (restrictToDivisor T j hj))
              (hlowImpl.isPullbackSeq_lowerTop T hV hdim hO hbal hj hcs Y q h hq E' hBEImpl htake hV'
                hdim' hO' hDB' hjE hcs' hZImpl hZ'))
        · refine absurd ?_ hZ'
          rw [hZeq, hZImpl]
          exact AlgebraicGeometry.Scheme.IdealSheafData.comap_top ..
      · rcases hshapeImpl ((T.pullbackAlong Y q h).withBoundary E') hV' hjE hdim' hO' hDB' hcs' with
          ⟨hZ', hpr', hmk', heq'⟩ | ⟨hZ', hb', hpr', hmk', heq'⟩
        · have htop : (containedComponentsIdeal T j hj).comap h = ⊤ := hZeq.symm.trans hZ'
          rw [heq, heq', BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
            BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups]
          refine IsPullbackBlowupSequence.sequenceOfBlowupsPullbackTo ?_ (containedComponentsIdeal T j hj) hb htop
          exact hfacts.isPullbackSeq_ambientTower T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
            (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
              (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
            ((isPullback_divisorPullbackMap hbc T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj)
              Y h (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake)).flip)
            (MarkedBlowupSequenceData.ofMarkedSequence (L (restrictTwistedToDivisor T j hj))).toBlowupSequenceData
            (MarkedBlowupSequenceData.ofMarkedSequence
              (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupSequenceData
            hpr hpr'
            (hdel.isPullbackSeq_ofMarkedSeq
              (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE) (restrictTwistedToDivisor T j hj)
              (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
                (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
              (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))
              (L (restrictTwistedToDivisor T j hj))
              (hlowImpl.isPullbackSeq_lowerMixed T hV hdim hO hbal hj hcs Y q h hq E' hBEImpl htake hV'
                hdim' hO' hDB' hjE hcs' hZImpl htop hZ'))
        · have hNeInProof : (containedComponentsIdeal T j hj).comap h ≠ ⊤ := fun hcc => hZ' (hZeq.trans hcc)
          have hbbImpl : IsBlowupAlongIdealSheaf (𝟙 Y) ((containedComponentsIdeal T j hj).comap h) :=
            isBlowupAlongIdealSheaf_id_comap_containedComponentsIdeal hres hfacts j T Y q h E' hV' hj hjE hZeq
          rw [heq, heq', BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
            BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
            BlowupSequenceData.prepend_toSequenceOfBlowups_congr hZeq hb' hbbImpl]
          refine IsPullbackBlowupSequence.prependImpl ?_ (containedComponentsIdeal T j hj) hb hbbImpl hNeInProof
          exact hfacts.isPullbackSeq_ambientTower T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hjE⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
            (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
              (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
            ((isPullback_divisorPullbackMap hbc T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj)
              Y h (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake)).flip)
            (MarkedBlowupSequenceData.ofMarkedSequence (L (restrictTwistedToDivisor T j hj))).toBlowupSequenceData
            (MarkedBlowupSequenceData.ofMarkedSequence
              (L (restrictTwistedToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupSequenceData
            hpr hpr'
            (hdel.isPullbackSeq_ofMarkedSeq
              (restrictTwistedToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE) (restrictTwistedToDivisor T j hj)
              (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
                (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
              (L (restrictTwistedToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))
              (L (restrictTwistedToDivisor T j hj))
              (hlowImpl.isPullbackSeq_lowerPre T hV hdim hO hbal hj hcs Y q h hq E' hBEImpl htake hV'
                hdim' hO' hDB' hjE hcs' hZImpl hNeInProof hZeq))
    · have hempty : orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hcs'
      have hlen' : (((canonicalAlgorithmRules hres).divisorFamily L j
          ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups).length = 0 := by
        refine divisorFamily_canonicalAlgorithmRules_length_eq_zero hres n L j _ hV' hdim' hO' hDB' hjE ?_
        rw [hmult]
        exact hempty
      exact hdel.isPullbackSeq_of_coSupport_empty T hV hj Y q h hq E' hV' hcs hempty _ hlen'
  · have hempty : orderAtLeastLocus T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    have hempty' : orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ := by
      rw [orderAtLeastLocus_withBoundary_pullbackAlong hbc T hV Y q h hq E' T.mult, hempty]
      exact Set.preimage_empty
    have hlen : (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups).length = 0 :=
      divisorFamily_canonicalAlgorithmRules_length_eq_zero hres n L j T hV hdim hO hbal hj hempty
    have hlen' : (((canonicalAlgorithmRules hres).divisorFamily L j
        ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups).length = 0 := by
      refine divisorFamily_canonicalAlgorithmRules_length_eq_zero hres n L j _ hV' hdim' hO' hDB' hjE ?_
      rw [hmult]
      exact hempty'
    exact hdel.isPullbackBlowupSequence_2 T.scheme Y h _ _ hlen' hlen

end DivisorReduction

end FunctorialResolution

end
