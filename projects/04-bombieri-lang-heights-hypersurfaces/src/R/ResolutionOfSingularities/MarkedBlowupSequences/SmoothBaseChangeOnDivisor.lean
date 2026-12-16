import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.SmoothPullbackCompatibility
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorFamilyCenters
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

private theorem isStrictPullbackBlowupSeq_ofSequenceOfBlowups {X X' : Scheme.{u}} (φ : X' ⟶ X) (B' : SequenceOfBlowups X')
    (B : SequenceOfBlowups X) (h : IsStrictPullbackBlowupSeq φ B' B) :
    IsStrictPullbackBlowupSeq φ (BlowupSequenceData.ofSequenceOfBlowups B').toSequenceOfBlowupsAux (BlowupSequenceData.ofSequenceOfBlowups B).toSequenceOfBlowupsAux := by
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have hlAImpl : (BlowupSequenceData.ofSequenceOfBlowups B').toSequenceOfBlowupsAux.length = B'.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.ofSequenceOfBlowups_length]
  have hlB : (BlowupSequenceData.ofSequenceOfBlowups B).toSequenceOfBlowupsAux.length = B.length := by
    rw [BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.ofSequenceOfBlowups_length]
  refine ⟨by rw [hlAImpl, hlB, hlen], fun i hi => σ i (hi.trans_eq hlAImpl), ?_, ?_, ?_⟩
  · simp only [BlowupSequenceData.toSequenceOfBlowups_isoObjZero, BlowupSequenceData.ofSequenceOfBlowups_isoObjZero]
    exact h0
  · intro i hi
    simp only [BlowupSequenceData.toSequenceOfBlowups_blowupMorphism, BlowupSequenceData.ofSequenceOfBlowups_blowupMorphism]
    exact hpb i (hi.trans_eq hlAImpl)
  · intro i hi
    simp only [BlowupSequenceData.toSequenceOfBlowups_center, BlowupSequenceData.ofSequenceOfBlowups_center]
    exact hc i (hi.trans_eq hlAImpl)

theorem IsStrictPullbackBlowupSeq.ofMarkedSequence {A B : MarkedIdealWithBoundary.{u}} (φ : A.scheme ⟶ B.scheme)
    (sAImpl : A.SequenceOfBlowups_2) (sBImpl : B.SequenceOfBlowups_2)
    (h : IsStrictPullbackBlowupSeq φ sAImpl.toSequenceOfBlowups sBImpl.toSequenceOfBlowups) :
    IsStrictPullbackBlowupSeq φ (MarkedBlowupSequenceData.ofMarkedSequence sAImpl).toBlowupSequenceData.toSequenceOfBlowupsAux
      (MarkedBlowupSequenceData.ofMarkedSequence sBImpl).toBlowupSequenceData.toSequenceOfBlowupsAux := by
  rw [MarkedBlowupSequenceData.blowupSequenceData_ofMarkedSequence sAImpl,
    MarkedBlowupSequenceData.blowupSequenceData_ofMarkedSequence sBImpl]
  exact isStrictPullbackBlowupSeq_ofSequenceOfBlowups φ _ _ h

theorem BlowupSequenceData.prepend_toSequenceOfBlowups_congr {X : Scheme.{u}} {Z Z' : X.IdealSheafData} (hZZ : Z = Z')
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X) Z') (d : BlowupSequenceData X) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux = (BlowupSequenceData.prependImpl Z' hZ' d).toSequenceOfBlowupsAux := by
  subst hZZ
  rfl

structure FlatOfSmooth : Prop where
  flat_of_smooth : ∀ (X Y : Scheme.{u}) (f : Y ⟶ X), AlgebraicGeometry.Smooth f →
    AlgebraicGeometry.Flat f

namespace DivisorReduction

structure StrictPullbackOfSmoothBaseChangeOnDivisor (n : ℕ) (L : PrincipalizationAssignment.{u}) (j : ℕ) : Prop where
  isStrictPullbackSeq_lowerTop :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hDimLeN : T.dim ≤ n) (hOrderAtLeMult : T.IsOrderBoundedByMult)
      (isBalancedLocallyOfFiniteType : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (orderAtLeastLocusIdeal : (orderAtLeastLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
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
      IsStrictPullbackBlowupSeq
        (divisorPullbackMap T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) Y h (E'.get ⟨j, hjE⟩)
          (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
        (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toSequenceOfBlowups
        (L (restrictToDivisor T j hj)).toSequenceOfBlowups
  isStrictPullbackSeq_lowerPre :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hDimLeN : T.dim ≤ n) (hOrderAtLeMult : T.IsOrderBoundedByMult)
      (isBalancedLocallyOfFiniteType : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (orderAtLeastLocusIdeal : (orderAtLeastLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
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
      (containedComponentsIdealPullback : containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE =
        (containedComponentsIdeal T j hj).comap h),
      IsStrictPullbackBlowupSeq
        (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h (E'.get ⟨j, hjE⟩)
          (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
        (L (restrictTwistedToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE)).toSequenceOfBlowups
        (L (restrictTwistedToDivisor T j hj)).toSequenceOfBlowups

def DivisorReductionSeqEqAmbient (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) (L : PrincipalizationAssignment.{u}) (j : ℕ)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hj : j < T.boundary.length) : Prop :=
  letI : AlgebraicGeometry.IsNoetherian T.scheme := isNoetherian_scheme_of_isAdmissible T hV
  (containedComponentsIdeal T j hj = ⊤ ∧
      ∃ (hpr : (MarkedBlowupSequenceData.ofMarkedSequence (L (restrictToDivisor T j hj))).CentersContainNoComponent)
        (hmkImpl : (ambientBlowupSeq hres blowupPreservesNoetherian T j hj (lowerIdealWithoutBlowup T)
            (lowerBoundaryWithoutBlowup T) (L (restrictToDivisor T j hj)) hpr).IsMarked
            T.objSpec T.ideal T.mult T.boundary),
        polynomialIdentity_2 hres blowupPreservesNoetherian T (fun S _ => L S) j =
          ((ambientBlowupSeq hres blowupPreservesNoetherian T j hj (lowerIdealWithoutBlowup T)
              (lowerBoundaryWithoutBlowup T) (L (restrictToDivisor T j hj)) hpr).toMarkedBlowupSequenceData
              T.objSpec T.ideal T.mult T.boundary hmkImpl).toMarkedSequenceOfBlowups) ∨
    (containedComponentsIdeal T j hj ≠ ⊤ ∧
      ∃ (hb : IsBlowupAlongIdealSheaf (𝟙 T.scheme) (containedComponentsIdeal T j hj))
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence (L (restrictTwistedToDivisor T j hj))).CentersContainNoComponent)
        (hmkImpl : (BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
            (ambientBlowupSeq hres blowupPreservesNoetherian T j hj (lowerIdealAfterBlowup T j hj)
              (lowerBoundaryAfterBlowup T j hj) (L (restrictTwistedToDivisor T j hj)) hpr)).IsMarked
            T.objSpec T.ideal T.mult T.boundary),
        polynomialIdentity_2 hres blowupPreservesNoetherian T (fun S _ => L S) j =
          ((BlowupSequenceData.prependImpl (containedComponentsIdeal T j hj) hb
              (ambientBlowupSeq hres blowupPreservesNoetherian T j hj (lowerIdealAfterBlowup T j hj)
                (lowerBoundaryAfterBlowup T j hj) (L (restrictTwistedToDivisor T j hj)) hpr)).toMarkedBlowupSequenceData
              T.objSpec T.ideal T.mult T.boundary hmkImpl).toMarkedSequenceOfBlowups)

theorem divisorFamily_isStrictPullbackBlowupSeq_of_smooth (hres : StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hbc : SmoothPullbackCompatibility.{u}) (hsfImpl : FlatOfSmooth.{u}) (n : ℕ) (L : PrincipalizationAssignment.{u})
    (j : ℕ) (hlowImpl : StrictPullbackOfSmoothBaseChangeOnDivisor n L j)
    (hshapeImpl : ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsOrderBoundedByMult → T.IsBalancedImpl hV.locallyOfFiniteType →
      (orderAtLeastLocus T.ideal T.mult).Nonempty → DivisorReductionSeqEqAmbient hres L j T hV hj)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hdim : T.dim ≤ n) (hO : T.IsOrderBoundedByMult)
    (hbal : T.IsBalancedImpl hV.locallyOfFiniteType) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.objSpec = q) (E' : List Y.IdealSheafData)
    (hBEImpl : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E')
    (htake : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl)
    (hdim' : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hO' : ((T.pullbackAlong Y q h).withBoundary E').IsOrderBoundedByMult)
    (hDB' : ((T.pullbackAlong Y q h).withBoundary E').IsBalancedImpl hV'.locallyOfFiniteType)
    (hjE : j < E'.length) :
    IsStrictPullbackBlowupSeq h
      (((canonicalAlgorithmRules hres).divisorFamily L j
        ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups)
      (((canonicalAlgorithmRules hres).divisorFamily L j T).toSequenceOfBlowups) := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := isNoetherian_scheme_of_isAdmissible T hV
  have : AlgebraicGeometry.IsNoetherian
      ((T.pullbackAlong Y q h).withBoundary E').scheme :=
    isNoetherian_scheme_of_isAdmissible _ hV'
  have : AlgebraicGeometry.IsNoetherian Y := isNoetherian_scheme_of_isAdmissible _ hV'
  have : AlgebraicGeometry.Flat h := hsfImpl.flat_of_smooth T.scheme Y h inferInstance
  rw [divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq hres L j ((T.pullbackAlong Y q h).withBoundary E'),
    divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq hres L j T]
  by_cases hcs : orderAtLeastLocus T.ideal T.mult = ∅
  · have hcs2 : orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      rw [orderAtLeastLocus_withBoundary_pullbackAlong hbc T hV Y q h hq E' T.mult, hcs] at hx
      exact hx
    rw [divisorReductionSeq_eq_empty_of_orderAtLeastLocus_eq_empty hres blowupPreservesNoetherian
        ((T.pullbackAlong Y q h).withBoundary E') (fun S _ => L S) j hjE hcs2,
      divisorReductionSeq_eq_empty_of_orderAtLeastLocus_eq_empty hres blowupPreservesNoetherian T
        (fun S _ => L S) j hj hcs]
    exact IsStrictPullbackBlowupSeq.of_length_zeroImpl h _ _ rfl rfl
  · have hcsne : (orderAtLeastLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have hcsne' : (orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty := by
      obtain ⟨x, hx⟩ := hcsne
      obtain ⟨y, rfl⟩ := h.surjective x
      refine ⟨y, ?_⟩
      rw [orderAtLeastLocus_withBoundary_pullbackAlong hbc T hV Y q h hq E' T.mult]
      exact hx
    have hpre : containedComponentsIdeal ((T.pullbackAlong Y q h).withBoundary E') j hjE
        = (containedComponentsIdeal T j hj).comap h :=
      hbc.preIdeal_comap T hV Y q h hq E' hBEImpl j hj hjE htake hV'
    have hsTImpl := hshapeImpl T hV hj hdim hO hbal hcsne
    have hsT' := hshapeImpl ((T.pullbackAlong Y q h).withBoundary E') hV' hjE hdim' hO' hDB' hcsne'
    unfold DivisorReductionSeqEqAmbient at hsTImpl hsT'
    rcases hsTImpl with ⟨hZImpl, hpr, divisorReductionAmbientBlowupSeq, hstepImpl⟩ | ⟨hZImpl, hb, hpr, divisorReductionAmbientBlowupSeq, hstepImpl⟩
    · rcases hsT' with ⟨hZ', hpr', hHsTHZ_4, hstep'⟩ | ⟨hZ', hHsTHZ, hHsTHZ_2, hHsTHZ_4, hHsTHZ_3⟩
      · rw [hstepImpl, hstep', BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
          BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups]
        exact hfacts.isStrictPullbackSeq_ambientTower _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
          (divisorPullbackMap T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) Y h (E'.get ⟨j, hjE⟩)
            (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
          ((isPullback_divisorPullbackMap hbc T j hj (lowerIdealWithoutBlowup T) (lowerBoundaryWithoutBlowup T) Y h
            (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake)).flip)
          (MarkedBlowupSequenceData.ofMarkedSequence (L (restrictToDivisor T j hj))).toBlowupSequenceData
          (MarkedBlowupSequenceData.ofMarkedSequence
            (L (restrictToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupSequenceData
          hpr hpr'
          (IsStrictPullbackBlowupSeq.ofMarkedSequence _ _ _
            (hlowImpl.isStrictPullbackSeq_lowerTop T hV hdim hO hbal hj hcsne Y q h hq E' hBEImpl htake
              hV' hdim' hO' hDB' hjE hcsne' hZImpl hZ'))
      · exfalso
        have htc : (containedComponentsIdeal T j hj).comap h = ⊤ := by
          rw [hZImpl]
          simp
        exact hZ' (hpre.trans htc)
    · rcases hsT' with ⟨hZ', hHsTHZ_2, hHsTHZ_4, hHsTHZ_3⟩ | ⟨containedComponentsIdealPullback, hb', hpr', hHsTHZ_4, hstep'⟩
      · have hcontra : (containedComponentsIdeal T j hj).comap h = ⊤ := by rw [← hpre]; exact hZ'
        exact absurd hcontra (comap_ne_top_of_surjective hbc                  h (containedComponentsIdeal T j hj) hZImpl)
      · rw [hstepImpl, hstep', BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups,
          BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups]
        have hbImpl : IsBlowupAlongIdealSheaf (𝟙 Y) ((containedComponentsIdeal T j hj).comap h) :=
          isBlowupAlongIdealSheaf_id_comap_containedComponentsIdeal hres hfacts j T Y q h E' hV' hj hjE hpre
        have hamb := hfacts.isStrictPullbackSeq_ambientTower _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hjE⟩).subschemeι h
          (divisorPullbackMap T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
            (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake))
          ((isPullback_divisorPullbackMap hbc T j hj (lowerIdealAfterBlowup T j hj) (lowerBoundaryAfterBlowup T j hj) Y h
            (E'.get ⟨j, hjE⟩) (get_eq_comap_get_boundary T j hj Y q h E' hjE htake)).flip)
          (MarkedBlowupSequenceData.ofMarkedSequence (L (restrictTwistedToDivisor T j hj))).toBlowupSequenceData
          (MarkedBlowupSequenceData.ofMarkedSequence
            (L (restrictTwistedToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE))).toBlowupSequenceData
          hpr hpr'
          (IsStrictPullbackBlowupSeq.ofMarkedSequence _ _ _
            (hlowImpl.isStrictPullbackSeq_lowerPre T hV hdim hO hbal hj hcsne Y q h hq E' hBEImpl htake
              hV' hdim' hO' hDB' hjE hcsne' hZImpl hpre))
        have key := hamb.prependImpl (containedComponentsIdeal T j hj) hb hbImpl
        rw [BlowupSequenceData.prepend_toSequenceOfBlowups_congr hpre hb' hbImpl
          (ambientBlowupSeq hres blowupPreservesNoetherian
            ((T.pullbackAlong Y q h).withBoundary E') j hjE
            (lowerIdealAfterBlowup ((T.pullbackAlong Y q h).withBoundary E') j hjE)
            (lowerBoundaryAfterBlowup ((T.pullbackAlong Y q h).withBoundary E') j hjE)
            (L (restrictTwistedToDivisor ((T.pullbackAlong Y q h).withBoundary E') j hjE)) hpr')]
        exact key

end DivisorReduction

end FunctorialResolution

end
