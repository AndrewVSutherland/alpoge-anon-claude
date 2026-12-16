import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatDescent
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactIdeal
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.BlowupsOfSchemes.BlowupSequences.IsomorphismTransport
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.MaxContactResolution
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

namespace FunctorialResolution

private theorem supportEqRange {X : Scheme.{u}} (I : X.IdealSheafData) :
    (↑I.support : Set ↥X) = Set.range (⇑I.subschemeι.base) := by
  simp

private theorem isEmpty_subscheme_top (X : Scheme.{u}) :
    IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := by
  have h2 : (↑(⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
    (Scheme.IdealSheafData.eq_top_iff_support_eq_empty (⊤ : X.IdealSheafData)).mp rfl
  rw [supportEqRange] at h2
  exact Set.range_eq_empty_iff.mp h2

theorem eq_top_of_imageIdealSheaf_eq_top {S X : Scheme.{u}} (σ : S ⟶ X) (J : S.IdealSheafData)
    (h : imageIdealSheaf σ J = ⊤) : J = ⊤ := by
  have hkerImpl : (J.subschemeι ≫ σ).ker = ⊤ := by
    rw [← imageIdealSheaf_eq_ker]
    exact h
  have hle : (⊤ : X.IdealSheafData).subschemeι.ker ≤ (J.subschemeι ≫ σ).ker :=
    le_of_eq (by rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, hkerImpl])
  have hZImpl : IsEmpty ↥J.subscheme := by
    refine ⟨fun z => ?_⟩
    exact (isEmpty_subscheme_top X).elim
      ((IsClosedImmersion.lift (⊤ : X.IdealSheafData).subschemeι (J.subschemeι ≫ σ) hle).base z)
  rw [Scheme.IdealSheafData.eq_top_iff_support_eq_empty, supportEqRange,
    Set.range_eq_empty_iff]
  exact hZImpl

private theorem boundary_dropTrivialBoundary_of_eq_nil (T : MarkedIdealWithBoundary.{u}) (h : T.boundary = []) :
    (MaxContactReduction.dropTrivialBoundary T).boundary = [] := by
  unfold MaxContactReduction.dropTrivialBoundary
  simp [h]

private theorem isBalanced_of_mult_eq_one (T : MarkedIdealWithBoundary.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.objSpec) (h : T.mult = 1) :
    T.IsBalancedImpl hft := by
  unfold MarkedIdealWithBoundary.IsBalancedImpl
  simp only [h]
  apply isDerivBalanced_one

private theorem toSequenceOfBlowups_heq_of_eq {S₁ S₂ : MarkedIdealWithBoundary.{u}} (h : S₁ = S₂)
    (L : PrincipalizationAssignment.{u}) : HEq (L S₁).toSequenceOfBlowups (L S₂).toSequenceOfBlowups := by
  cases h
  rfl

namespace MaxContactFunctoriality

theorem isPushforward_of_isSmoothDivisor
    (hinv : ComapIsoInvariance.{u}) (P Q : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u})
    (L L' : PrincipalizationAssignment.{u})
    (hstar : MaxContactCoverProperties hinv P A)
    (hdes : DescentHypotheses hinv P A L)
    (hdivImpl : ∀ j : ℕ, IsBoundaryDivisorReduction P j (A j) L)
    (hlowImpl : IsMaxOrderReduction Q L L')
    (hdimlink : ∀ a b : ℕ, a < b → P b → Q a)
    (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) (hP : P T.dim) (hordImpl : T.IsOrderBoundedByMult)
    (hbdry : T.boundary = []) (hmult : T.mult = 1)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [IsClosedImmersion e] (hq : e ≫ T.objSpec = q)
    (hsmImpl : IsSmoothDivisor T.objSpec (Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (hJvalid : (T.subst Y q J []).IsAdmissibleImpl)
    (hJdim : (T.subst Y q J []).dim < T.dim)
    (hJideal : T.ideal = imageIdealSheaf e J) :
    IsPushforwardBlowupSeq e (L (T.subst Y q J [])).toSequenceOfBlowups
      (maxContactPrincipalization hinv A T).toSequenceOfBlowups := by
  have hValuationIdentityIdentity : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) :=
    (MarkedIdealWithBoundary.isOrderBoundedByMult_iff T).mp hordImpl
  have hQdim : Q (T.subst Y q J []).dim := hdimlink _ _ hJdim hP
  by_cases hemp : orderAtLeastLocus T.ideal T.mult = ∅
  · have hlen0 : (maxContactPrincipalization hinv A T).length = 0 :=
      length_eq_zero_of_orderAtLeastLocus_eq_empty hinv P A T hvImpl hP hValuationIdentityIdentity hemp
    have h1 : orderAtLeastLocus T.ideal 1 = ∅ := by
      rw [← hmult]
      exact hemp
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx1 : x ∈ orderAtLeastLocus T.ideal 1 := (mem_orderAtLeastLocus_one_iff T.ideal x).mpr hx
      rw [h1] at hx1
      exact hx1
    have htop : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.eq_top_iff_support_eq_empty T.ideal).mpr hsupp
    have hJtop : J = ⊤ := by
      refine eq_top_of_imageIdealSheaf_eq_top e J ?_
      rw [← hJideal]
      exact htop
    have hS : (L (T.subst Y q J [])).length = 0 := by
      refine hlowImpl.trivial_of_coSupport_empty (T.subst Y q J []) hJvalid hQdim ?_
      rw [MarkedIdealWithBoundary.withSchemeIdealBoundary_ideal, MarkedIdealWithBoundary.withSchemeIdealBoundary_mult, hJtop, hmult]
      exact orderAtLeastLocus_top_eq_empty 1 le_rfl
    exact IsPushforwardBlowupSeq.of_length_eq_zero e _ _ hS hlen0
  · have hNeInProof : (orderAtLeastLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hH : OrderReductionHypotheses P T := ⟨hP, hValuationIdentityIdentity, hNeInProof, hvImpl⟩
    have hdropHyp : OrderReductionHypotheses P (MaxContactReduction.dropTrivialBoundary T) := hH.dropTrivialBoundary hdes
    have hSb : (MaxContactReduction.dropTrivialBoundary T).boundary = [] := boundary_dropTrivialBoundary_of_eq_nil T hbdry
    have hValuationIdentity_2 : (MaxContactReduction.dropTrivialBoundary T).mult = 1 := hmult
    have hSqImpl : e ≫ (MaxContactReduction.dropTrivialBoundary T).objSpec = q := hq
    have hSsm : IsSmoothDivisor (MaxContactReduction.dropTrivialBoundary T).objSpec (Scheme.Hom.ker e) := hsmImpl
    have hSsubImpl : ((MaxContactReduction.dropTrivialBoundary T).subst Y q J []).IsAdmissibleImpl := hJvalid
    have hSideal : (MaxContactReduction.dropTrivialBoundary T).ideal = imageIdealSheaf e J := hJideal
    have hci : @IsClosedImmersion Y (MaxContactReduction.dropTrivialBoundary T).scheme e :=
      inferInstanceAs (IsClosedImmersion e)
    have hhyp : IsStrictPullbackBlowupSeq (MaxContactCoverData.coverMapImpl (MaxContactReduction.dropTrivialBoundary T) hdropHyp.valid)
        (coverBlowupSequence hinv A (MaxContactReduction.dropTrivialBoundary T) hdropHyp.valid).toSequenceOfBlowupsAux
        (A 0 ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e])).toSequenceOfBlowups :=
      hstar.hypersurfaceImpl (MaxContactReduction.dropTrivialBoundary T) hdropHyp hSb hValuationIdentity_2 Y q e hSqImpl hSsm J hSsubImpl hSideal
    obtain ⟨d, hm, hpb, hmainImpl⟩ := exists_blowupSequenceData_isStrictPullback_cover hinv P A L hstar hdes T hH
    have hflatImpl := hdes.flat_coverMap (MaxContactReduction.dropTrivialBoundary T) hdropHyp
    have hsurj := hdes.surjective_coverMap (MaxContactReduction.dropTrivialBoundary T) hdropHyp
    have hequiv : d.toSequenceOfBlowupsAux.IsomorphicImpl_2
        (A 0 ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e])).toSequenceOfBlowups :=
      @IsStrictPullbackBlowupSeq.sizeBound _ _ _ hflatImpl hsurj _ _ _ _ hpb hhyp (SequenceOfBlowups.isomorphic_refl _)
    have hmainseq : (maxContactPrincipalization hinv A T).toSequenceOfBlowups = d.toSequenceOfBlowupsAux := by
      rw [hmainImpl, ← MaxContactCoverData.asMarkedSeq_eq_toMarkedSequence_of_isMarked T d hm]
      exact MaxContactCoverData.asMarkedSeq_toSequenceOfBlowups T d hm
    have hequiv2 :
        (A 0 ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e])).toSequenceOfBlowups.IsomorphicImpl_2
          (maxContactPrincipalization hinv A T).toSequenceOfBlowups := by
      rw [hmainseq]
      exact hequiv.symm
    have hKerSubschemeIsoIdentity : (kerSubschemeIso e).inv ≫ (Scheme.Hom.ker e).subschemeι = e :=
      kerSubschemeIso_inv_comp e
    have hsmInv : AlgebraicGeometry.Smooth ((kerSubschemeIso e).inv) := inferInstance
    have hsuInv : AlgebraicGeometry.Surjective ((kerSubschemeIso e).inv) := inferInstance
    have hkerdata := hdes.valid_subst_ker T hvImpl Y q e hq J hJvalid (kerSubschemeIso e).inv hKerSubschemeIsoIdentity
    have hMaxContactReductionIdentity_2 : ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e]).IsAdmissibleImpl :=
      hdes.valid_withDivisor T hvImpl hbdry Y q e hq hsmImpl
    have hMaxContactReductionEqBy_3 : P ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e]).dim := by
      rw [MarkedIdealWithBoundary.withBoundary_dim]
      exact hP
    have hMaxContactReductionEqBy : ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e]).IsOrderBoundedByMult := by
      rw [MarkedIdealWithBoundary.isOrderBoundedByMult_iff]
      exact hValuationIdentityIdentity
    have hAlgebraicGeometryLocallyOf : AlgebraicGeometry.LocallyOfFiniteType
        ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e]).objSpec :=
      hMaxContactReductionIdentity_2.locallyOfFiniteType
    have hMaxContactReductionIdentity : ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e]).mult = 1 := by
      rw [MarkedIdealWithBoundary.withBoundary_mult]
      exact hValuationIdentity_2
    have hMaxContactReductionIdentity_3 : ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e]).IsBalancedImpl hAlgebraicGeometryLocallyOf :=
      isBalanced_of_mult_eq_one _ hAlgebraicGeometryLocallyOf hMaxContactReductionIdentity
    have hMaxContactReductionEqBy_2 : 0 < ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e]).boundary.length := by
      rw [MarkedIdealWithBoundary.withBoundary_boundary]
      exact Nat.zero_lt_one
    have hVsub : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)
        (imageIdealSheaf (kerSubschemeIso e).inv J) []).IsAdmissibleImpl := hkerdata.1
    have hDsub : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)
        (imageIdealSheaf (kerSubschemeIso e).inv J) []).dim < T.dim := by
      rw [hkerdata.2]
      exact hJdim
    have hIdsub : T.ideal
        = imageIdealSheaf (Scheme.Hom.ker e).subschemeι
            (imageIdealSheaf (kerSubschemeIso e).inv J) := by
      have h1 := imageIdealSheaf_comp_comap_of_isIso (kerSubschemeIso e).inv
        (Scheme.Hom.ker e).subschemeι (imageIdealSheaf (kerSubschemeIso e).inv J)
      rw [imageIdealSheafEqJ, hKerSubschemeIsoIdentity] at h1
      rw [hJideal]
      exact h1
    have hpushD : IsPushforwardBlowupSeq (Scheme.Hom.ker e).subschemeι
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)
            (imageIdealSheaf (kerSubschemeIso e).inv J) [])).toSequenceOfBlowups
        (A 0 ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e])).toSequenceOfBlowups :=
      (hdivImpl 0).pushforward ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e]) hMaxContactReductionIdentity_2
        hMaxContactReductionEqBy_3 hMaxContactReductionEqBy hMaxContactReductionIdentity_3 hMaxContactReductionEqBy_2 hMaxContactReductionIdentity (imageIdealSheaf (kerSubschemeIso e).inv J) hVsub hDsub hIdsub
    have hSchemeKer : Q (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)
        (imageIdealSheaf (kerSubschemeIso e).inv J) []).dim := hdimlink _ _ hDsub hP
    have hKerSubschemeIsoScheme : (kerSubschemeIso e).inv ≫ (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)
        (imageIdealSheaf (kerSubschemeIso e).inv J) []).objSpec = q := by
      have h0 : (kerSubschemeIso e).inv
          ≫ ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec) = q := by
        rw [← Category.assoc, hKerSubschemeIsoIdentity]
        exact hq
      exact h0
    have htripleeq : ((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)
        (imageIdealSheaf (kerSubschemeIso e).inv J) []).pullbackAlong Y q
          (kerSubschemeIso e).inv).withBoundary []
        = T.subst Y q J [] := by
      show T.subst Y q
          ((imageIdealSheaf (kerSubschemeIso e).inv J).comap (kerSubschemeIso e).inv) []
        = T.subst Y q J []
      rw [imageIdealSheafEqJ]
    have hbe : MarkedIdealWithBoundary.SameNontrivialBoundary
        ((T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)
          (imageIdealSheaf (kerSubschemeIso e).inv J) []).pullbackAlong Y q
            (kerSubschemeIso e).inv).boundary [] :=
      MarkedIdealWithBoundary.SameNontrivialBoundary.reflImpl []
    have hvalid' : (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)
        (imageIdealSheaf (kerSubschemeIso e).inv J) []).pullbackAlong Y q
          (kerSubschemeIso e).inv).withBoundary []).IsAdmissibleImpl := by
      rw [htripleeq]
      exact hJvalid
    have hQ' : Q (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)
        (imageIdealSheaf (kerSubschemeIso e).inv J) []).pullbackAlong Y q
          (kerSubschemeIso e).inv).withBoundary []).dim := by
      rw [htripleeq]
      exact hQdim
    have hstrict := @IsMaxOrderReduction.smooth_pullback_strict Q L L' hlowImpl
      (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)
        (imageIdealSheaf (kerSubschemeIso e).inv J) []) hVsub hSchemeKer Y q ((kerSubschemeIso e).inv)
      hsmInv hsuInv hKerSubschemeIsoScheme [] hbe hvalid' hQ'
    have hLeq : (L (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)
        (imageIdealSheaf (kerSubschemeIso e).inv J) []).pullbackAlong Y q
          (kerSubschemeIso e).inv).withBoundary [])).toSequenceOfBlowups
        = (L (T.subst Y q J [])).toSequenceOfBlowups :=
      eq_of_heq (toSequenceOfBlowups_heq_of_eq htripleeq L)
    have hstrict2 : IsStrictPullbackBlowupSeq ((kerSubschemeIso e).inv)
        (L (T.subst Y q J [])).toSequenceOfBlowups
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.objSpec)
            (imageIdealSheaf (kerSubschemeIso e).inv J) [])).toSequenceOfBlowups := by
      rw [← hLeq]
      exact hstrict
    have hpushY : IsPushforwardBlowupSeq e (L (T.subst Y q J [])).toSequenceOfBlowups
        (A 0 ((MaxContactReduction.dropTrivialBoundary T).withBoundary [Scheme.Hom.ker e])).toSequenceOfBlowups :=
      IsPushforwardBlowupSeq.iso_hom_comp (kerSubschemeIso e).inv (Scheme.Hom.ker e).subschemeι e
        hKerSubschemeIsoIdentity.symm hstrict2 hpushD
    exact IsPushforwardBlowupSeq.of_isomorphic e hpushY hequiv2

end MaxContactFunctoriality

end FunctorialResolution
