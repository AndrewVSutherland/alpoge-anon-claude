import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossingsWithoutUnitIdeals
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossingsSmoothBaseChange
import R.ResolutionOfSingularities.EtaleCoordinates.SmoothDivisorEtaleChart
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheafFieldBaseChange
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheaf
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.EtaleCoordinates.DerivativeIdealSheafSmoothPullback
import R.BlowupsOfSchemes.BlowupSequences.FieldBaseChangeAdmissible
import R.BlowupsOfSchemes.BlowupSequences.IsoBlowupRemovalBaseChange
import R.BlowupsOfSchemes.BlowupSequences.IsoBlowupRemoval
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.BlowupsOfSchemes.BlowupSequences.SmoothPullbackAdmissible
import R.BlowupsOfSchemes.BlowupSequences.StrictPullbackCriterion
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.BlowupsOfSchemes.BlowupSequences.DisjointUnionOfOpens
import R.BlowupsOfSchemes.EmbeddedResolution.VanishingIdealHypotheses
import R.ResolutionOfSingularities.OrderReduction.IsMaxContactHypersurface
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactIdeal
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactEtaleUniqueness
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.OrderReduction.TunedSheafSuccLe
import R.ResolutionOfSingularities.LogDerivativeIdeals.TunedIdeal
import R.ResolutionOfSingularities.DerivativeIdeals.TunedSheafBlowupSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.CertificateOpenRestriction
import R.ResolutionOfSingularities.MonomialPrincipalization.PrincipalizationCertificateClosed
import R.ResolutionOfSingularities.EtaleCoordinates.KrullDimEtaleBaseChange
import R.ResolutionOfSingularities.OrderReduction.FiniteKrullDim
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.CanonicalPrincipalization
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MonomialPrincipalization.ComapSubmodule
import R.ResolutionOfSingularities.MonomialPrincipalization.BoundaryRelabeling
import R.ResolutionOfSingularities.EtaleCoordinates.MaxContactHypersurfaceFieldBaseChange
import R.ResolutionOfSingularities.OrderReduction.SmoothDivisorSmoothPullback
import R.ResolutionOfSingularities.OrderReduction.TunedMarkedBlowupSeq
import R.ResolutionOfSingularities.OrderReduction.LowerDimReductionFieldBaseChange
import R.ResolutionOfSingularities.OrderReduction.OrderCertificateDescent
import R.ResolutionOfSingularities.OrderReduction.MaxContactGeometryHypotheses
import R.ResolutionOfSingularities.StrictTransforms.MaxContactGeometry
import R.ResolutionOfSingularities.OrderReduction.CoverDescent
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.BoundarySeparation
import R.ResolutionOfSingularities.OrderReduction.MaxContactResolution
import R.ResolutionOfSingularities.OrderReduction.CoverTriple
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.MultiplicityOneCover
import R.ResolutionOfSingularities.OrderReduction.MaxContactOrderReduction
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.EmptyOrderLocusAfterReduction
import R.ResolutionOfSingularities.OrderReduction.OrderReductionFieldBaseChange
import R.ResolutionOfSingularities.OrderReduction.FaithfullyFlatDescent
import R.ResolutionOfSingularities.OrderReduction.RemoveUnitIdeals
import R.ResolutionOfSingularities.OrderReduction.MaxContactFunctoriality
import R.ResolutionOfSingularities.OrderReduction.MaxContactCover
import R.ResolutionOfSingularities.OrderReduction.EtalePullbackOfMaxContact
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverDescent
import R.ResolutionOfSingularities.OrderReduction.SmoothPullbackMaxContactCover
import R.ResolutionOfSingularities.OrderReduction.MaxContactCoverProperties
import R.ResolutionOfSingularities.OrderReduction.BoundarySeparationBaseChange
import R.ResolutionOfSingularities.OrderReduction.OrderCertificatesMultiplicityOne
import R.ResolutionOfSingularities.OrderReduction.HypersurfaceReductionFunctoriality
import R.ResolutionOfSingularities.OrderReduction.SeparateBoundaryFieldBaseChange
import R.ResolutionOfSingularities.OrderReduction.SameNontrivialBoundary
import R.ResolutionOfSingularities.OrderReduction.LastObjIsoPullback
import R.BlowupsOfSchemes.EmbeddedResolution.FunctorialPrincipalization
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.OrderReduction.Append
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MonomialPrincipalization.IsoInvariance
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionNonincreasing
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace FunctorialResolution.CompMemFilterConsTheory

theorem tunedSheafProperties : TunedSheafProperties.{u} :=
  tunedSheafProperties_of_succ_le_of_mul_le tunedSheaf_succ_le.{u} tunedSheafMulLeAdd.{u}

theorem maxContactHypersurfacesEtaleEquivalent : MaxContactHypersurfacesEtaleEquivalent.{u} := by
  apply FunctorialResolution.exists_etale_equalizing_isMaxContactHypersurface

theorem validPullbackAlongSmooth : OrderReduction.ValidPullbackAlongSmooth.{u} := by
  rw [OrderReduction.validPullbackAlongSmooth_iff]
  intro T hV Y q h hsmImpl hqc hq
  have : AlgebraicGeometry.Smooth h := hsmImpl
  have : AlgebraicGeometry.QuasiCompact q := hqc
  exact MarkedIdealWithBoundary.isAdmissible_pullbackAlong_of_smooth T hV Y q h hq

theorem validBaseChange : OrderReductionFieldBaseChange.ValidBaseChange.{u} := by
  unfold FunctorialResolution.OrderReductionFieldBaseChange.ValidBaseChange
  intros
  apply MarkedIdealWithBoundary.isAdmissible_baseChange
  all_goals assumption

theorem orderAtBaseChangeEq : OrderReductionFieldBaseChange.OrderAtBaseChangeEq.{u} := by
  intro T L _ _ f hV y
  have : CharZero T.base := f.charZero
  cases hV
  have : AlgebraicGeometry.Smooth T.objSpec := by assumption
  exact FunctorialResolution.orderAt_comap_fieldBaseChange T.objSpec (CommRingCat.ofHom f) T.ideal y

private theorem derivIdealSheafIter_comap_of_isPullback
    {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} (pXImpl : X ⟶ Spec (CommRingCat.of k))
    (pYImpl : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth pXImpl] [AlgebraicGeometry.Smooth pYImpl]
    (f : k →+* L) (q : Y ⟶ X)
    (hq : IsPullback q pYImpl pXImpl (specMapOfFieldHom k L f))
    (I : X.IdealSheafData) (r : ℕ) :
    derivIdealSheafIterate L pYImpl r (I.comap q)
      = (derivIdealSheafIterate k pXImpl r I).comap q := by
  have hspec : specMapOfFieldHom k L f = Spec.map (CommRingCat.ofHom f) := rfl
  rw [hspec] at hq
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : Y ≅ pullback pXImpl (Spec.map (CommRingCat.ofHom f)),
        e.hom ≫ pullback.fst pXImpl (Spec.map (CommRingCat.ofHom f)) = q ∧
          e.hom ≫ pullback.snd pXImpl (Spec.map (CommRingCat.ofHom f)) = pYImpl :=
    ⟨hq.isoPullback, hq.isoPullback_hom_fst, hq.isoPullback_hom_snd⟩
  clear hq
  subst hfst
  subst hsnd
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have key := derivIdealSheafIterate_comap_fieldBaseChange pXImpl (CommRingCat.ofHom f) r I
  have h2 := derivIdealSheafIterate_comap L
      (pullback.snd pXImpl (Spec.map (CommRingCat.ofHom f))) e.hom r
      (I.comap (pullback.fst pXImpl (Spec.map (CommRingCat.ofHom f))))
  have hc1 : I.comap (e.hom ≫ pullback.fst pXImpl (Spec.map (CommRingCat.ofHom f)))
      = (I.comap (pullback.fst pXImpl (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have hc2Impl : (derivIdealSheafIterate k pXImpl r I).comap
        (e.hom ≫ pullback.fst pXImpl (Spec.map (CommRingCat.ofHom f)))
      = ((derivIdealSheafIterate k pXImpl r I).comap
          (pullback.fst pXImpl (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  rw [hc1, hc2Impl, h2, key]

theorem derivIdealSheafIterate_comm_baseChange : DerivIdealSheafIterateCommBaseChange.{u} := by
  unfold DerivIdealSheafIterateCommBaseChange
  intros
  apply derivIdealSheafIter_comap_of_isPullback <;> assumption

theorem isBalanced_baseChange (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (T.baseChangeImpl K f).objSpec)
    (hB : T.IsBalancedImpl hV.locallyOfFiniteType) :
    (T.baseChangeImpl K f).IsBalancedImpl hft := by
  have : CharZero T.base := f.charZero
  have hlft : AlgebraicGeometry.LocallyOfFiniteType T.objSpec := hV.locallyOfFiniteType
  have hsmImpl : AlgebraicGeometry.Smooth T.objSpec := by
    clear hB
    cases hV
    assumption
  have hftImpl : AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd T.objSpec
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f))) := hft
  have hB' : FunctorialResolution.IsDerivBalanced T.base T.objSpec T.ideal T.mult := hB
  have hgoal : FunctorialResolution.IsDerivBalanced K
      (CategoryTheory.Limits.pullback.snd T.objSpec
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))
      (T.ideal.comap (CategoryTheory.Limits.pullback.fst T.objSpec
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))) T.mult := by
    apply FunctorialResolution.isDerivBalanced_of_pow_le
    intro i hi
    rw [FunctorialResolution.derivIdealSheafIterate_comap_fieldBaseChange (L := K) T.objSpec
        (CommRingCat.ofHom f) i T.ideal,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
    exact FunctorialResolution.IsDerivBalanced.derivIdealSheafIterate_pow_le T.base T.objSpec hB' hi
  exact hgoal

theorem maxContactFunctorialityDropTrivial : MaxContactFunctoriality.DropTrivialBoundaryAdmissible.{u} := by
  intro T hV
  have key : ∀ L : List T.scheme.IdealSheafData,
      MarkedIdealWithBoundary.SameNontrivialBoundary T.boundary L → (T.withBoundary L).IsAdmissibleImpl := by
    intro L hL
    have hL' := hL.symm
    apply MarkedIdealWithBoundary.validOfSameNontrivialBoundary <;> assumption
  rw [MaxContactReduction.dropTrivialBoundary_def]
  apply key
  rw [MarkedIdealWithBoundary.sameNontrivialBoundary_iff]
  simp [MarkedIdealWithBoundary.nontrivialPart, List.filter_filter]
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem filterNeTop_cons_top {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    FunctorialResolution.filterNeTop ((⊤ : X.IdealSheafData) :: L) = FunctorialResolution.filterNeTop L := by
  simp [FunctorialResolution.filterNeTop]

private theorem filterNeTop_cons_of_ne_top {X : Scheme.{u}}
    {D : X.IdealSheafData} (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    FunctorialResolution.filterNeTop (D :: L) = D :: FunctorialResolution.filterNeTop L := by
  simp [FunctorialResolution.filterNeTop, hD]

private theorem filterNeTop_map_filter_append {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤)
    (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (R : List Y.IdealSheafData) (L : List X.IdealSheafData) :
    FunctorialResolution.filterNeTop (List.map f (List.filter p L) ++ R)
      = FunctorialResolution.filterNeTop (List.map f L ++ R) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
      by_cases hpD : p D = true
      · rw [List.filter_cons, if_pos hpD, List.map_cons, List.map_cons,
          List.cons_append, List.cons_append]
        by_cases hfDImpl : f D = ⊤
        · rw [hfDImpl, filterNeTop_cons_top, filterNeTop_cons_top]
          exact ih
        · rw [filterNeTop_cons_of_ne_top hfDImpl, filterNeTop_cons_of_ne_top hfDImpl, ih]
      · have hDtop : D = ⊤ := hp D (by simpa using hpD)
        rw [List.filter_cons, if_neg hpD, List.map_cons, List.cons_append, hDtop, hf,
          filterNeTop_cons_top]
        exact ih

private theorem filterNeTop_boundary_filter {X : Scheme.{u}}
    (d : BlowupSequenceData X) (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (L : List X.IdealSheafData) (i : ℕ) :
    FunctorialResolution.filterNeTop (d.boundaryFrom (List.filter p L) i)
      = FunctorialResolution.filterNeTop (d.boundaryFrom L i) := by
  rw [BlowupSequenceData.boundary_eq_map_iteratedStrictTransform_append d (List.filter p L) i,
    BlowupSequenceData.boundary_eq_map_iteratedStrictTransform_append d L i]
  exact filterNeTop_map_filter_append (d.injectiveIdentity_2 i)
    (d.iteratedStrictTransform_top i) p hp (d.boundaryFrom [] i) L

theorem isMarked_of_isMarked_dropTrivialBoundary (T : MarkedIdealWithBoundary.{u}) (_hV : T.IsAdmissibleImpl)
    (d : BlowupSequenceData T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ)
    (h : d.IsMarked T.objSpec I m (MaxContactReduction.dropTrivialBoundary T).boundary) :
    d.IsMarked T.objSpec I m T.boundary := by
  refine ⟨h.divisibleImpl, h.center_order, h.center_smooth, ?_⟩
  intro i hi
  have key : FunctorialResolution.filterNeTop (d.boundaryFrom (MaxContactReduction.dropTrivialBoundary T).boundary i)
      = FunctorialResolution.filterNeTop (d.boundaryFrom T.boundary i) := by
    rw [MaxContactReduction.dropTrivialBoundary_boundary]
    refine filterNeTop_boundary_filter d _ ?_ T.boundary i
    intro D hD
    simpa using hD
  exact hasStrictNormalCrossingsWith_of_filterNeTop_eq _ _ _ _ key (h.center_snc i hi)

theorem forall_isMarked_of_isMarked_dropTrivialBoundary : MaxContactFunctoriality.MarkedOfMarkedDropTrivialBoundary.{u} := by
  intro T hV d h
  exact isMarked_of_isMarked_dropTrivialBoundary T hV d T.ideal T.mult h

theorem orderCertificateLocalToGlobal : OrderCertificateLocalToGlobal.{u} := by
  intro k _ W p N μ Mem Z h
  exact FunctorialResolution.OrderCertificate.localizeImpl (fun z _ => (h z).choose)
    (fun z _ => (h z).choose_spec.1) (fun z _ => (h z).choose_spec.2)

theorem isSmoothDivisorStableUnderSmoothPullback : IsSmoothDivisorStableUnderSmoothPullback.{u} := by
  unfold FunctorialResolution.IsSmoothDivisorStableUnderSmoothPullback
  intros
  exact FunctorialResolution.isSmoothDivisor_comap_of_mem_inStrictNormalCrossingPosition _ _ _
      (FunctorialResolution.inStrictNormalCrossingPosition_singleton_of_isSmoothDivisor _ _ (by assumption)) _
      (List.mem_singleton_self _)

theorem maxContactHypersurfaceSmoothPullback : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u} :=
  maxContactHypersurfaceSmoothPullback_of_isSmoothDivisorStableUnderSmoothPullback isSmoothDivisorStableUnderSmoothPullback.{u}

theorem unfoldIsMaxContactHypersurface : CharZeroSchemeCondition_2.{u} := by
  unfold CharZeroSchemeCondition_2
  intros
  apply FunctorialResolution.IsMaxContactHypersurface.isMaxContactHypersurfaceComap
  assumption

private theorem isMaxContactInvariant_balancedTunedSheaf (htf : TunedSheafProperties.{u})
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : FunctorialResolution.MaxOrderEq I m) :
    FunctorialResolution.IsMaxContactInvariant k p (FunctorialResolution.balancedTunedSheaf k p I m) (FunctorialResolution.tuningExponent m) := by
  apply FunctorialResolution.isMaxContactInvariant_of_mul_le
  rw [FunctorialResolution.maxContactIdeal_eq_derivIdealSheafIterate, FunctorialResolution.balancedTunedSheaf_eq]
  exact htf.isMaxContactInvariantTunedSheaf k X p I m hm hmax
    (FunctorialResolution.tuningExponent m) (FunctorialResolution.one_le_tuningExponent m)

theorem isMaxContactInvariantBalancedTuned_of_tunedSheafProperties (htf : TunedSheafProperties.{u}) :
    BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u} := by
  unfold FunctorialResolution.BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned
  intros
  apply isMaxContactInvariant_balancedTunedSheaf htf
  all_goals assumption

theorem isAdmissible_withBoundary_ker_of_isSmoothDivisor (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hD : IsSmoothDivisor T.objSpec (Scheme.Hom.ker e)) :
    (T.withBoundary [Scheme.Hom.ker e]).IsAdmissibleImpl := by
  have hsmImpl : AlgebraicGeometry.Smooth T.objSpec := by
    cases hV
    assumption
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have hsnc : FunctorialResolution.InStrictNormalCrossingPosition T.objSpec [Scheme.Hom.ker e] :=
    FunctorialResolution.inStrictNormalCrossingPosition_singleton_of_isSmoothDivisor T.objSpec (Scheme.Hom.ker e) hD
  cases hV
  constructor <;> assumption

private theorem removeUnitIdeals_eq_nontrivialPart {X : Scheme.{u}} (L : List X.IdealSheafData) :
    FunctorialResolution.MaxContactFunctoriality.removeUnitIdeals L = FunctorialResolution.MarkedIdealWithBoundary.nontrivialPart L := by
  unfold FunctorialResolution.MaxContactFunctoriality.removeUnitIdeals FunctorialResolution.MarkedIdealWithBoundary.nontrivialPart
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem smoothPullbackTriple_eq_pullbackWithNontrivialBoundary (S : FunctorialResolution.MarkedIdealWithBoundary.{u})
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q] :
    FunctorialResolution.MaxContactFunctoriality.smoothPullbackTriple S q = FunctorialResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q := by
  unfold FunctorialResolution.MaxContactFunctoriality.smoothPullbackTriple FunctorialResolution.NontrivialBoundary.pullbackWithNontrivialBoundary
  rw [removeUnitIdeals_eq_nontrivialPart]
  rfl

theorem separateBoundary_pullback_of_smooth (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) :
    MaxContactFunctoriality.RootMaxContactCoverProperties hinv P A := by
  unfold FunctorialResolution.MaxContactFunctoriality.RootMaxContactCoverProperties
  intro hstar hinImpl hMC hAdm hmono B hspec hshift T T' hPdimT hPdimOther S hV hO hdimS H hH hHsnc hlive
    X' q hsmImpl hV' hdim' hHImpl inStrictNormalCrossingPositionBase
  have : AlgebraicGeometry.Smooth q := hsmImpl
  have heq : FunctorialResolution.MaxContactFunctoriality.smoothPullbackTriple S q = FunctorialResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q :=
    smoothPullbackTriple_eq_pullbackWithNontrivialBoundary S q
  have hV2 : (FunctorialResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).IsAdmissibleImpl := by
    rw [← heq]; exact hV'
  have hdim2 : (FunctorialResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).dim ≤ T'.dim := by
    rw [← heq]; exact hdim'
  have hH2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (FunctorialResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).objSpec],
      FunctorialResolution.IsMaxContactHypersurface (FunctorialResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).base
        (FunctorialResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).objSpec (FunctorialResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).ideal
        (FunctorialResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).mult (H.comap q) := by
    intro inst
    have hft2Impl : AlgebraicGeometry.LocallyOfFiniteType
        (FunctorialResolution.MaxContactFunctoriality.smoothPullbackTriple S q).objSpec := inst
    exact FunctorialResolution.MaxContactFunctoriality.isMaxContactHypersurface_of_triple_eq heq.symm inst hft2Impl
      (H.comap q) (H.comap q) HEq.rfl hHImpl
  have hH2snc : FunctorialResolution.InStrictNormalCrossingPosition (FunctorialResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).objSpec
      [H.comap q] :=
    FunctorialResolution.MaxContactFunctoriality.inStrictNormalCrossingPosition_of_triple_eq heq.symm [H.comap q] [H.comap q]
      HEq.rfl inStrictNormalCrossingPositionBase
  have hmainImpl := FunctorialResolution.MaxContactFunctoriality.isPullbackBlowupSequence_reduceAlongHypersurface_lowerDimensionalFamily.{u, u} hstar
    hinImpl hMC hAdm hinv P hmono A B hspec hshift T T' hPdimT hPdimOther S hV hO hdimS hlive H hH hHsnc q hV2
    hdim2 hH2 hH2snc
  have hstepImpl : (FunctorialResolution.MaxContactReduction.reduceAlongHypersurface hinv T'
        (FunctorialResolution.MaxContactFunctoriality.lowerDimensionalFamily A T')
        (FunctorialResolution.MaxContactFunctoriality.smoothPullbackTriple S q) (H.comap q)).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      = (FunctorialResolution.MaxContactReduction.reduceAlongHypersurface hinv T' (FunctorialResolution.MaxContactFunctoriality.lowerDimensionalFamily A T')
        (FunctorialResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q) (H.comap q)).toMarkedSequenceOfBlowups.toSequenceOfBlowups :=
    eq_of_heq (FunctorialResolution.MaxContactFunctoriality.reduceAlongHypersurface_toSequenceOfBlowups_heq hinv T'
      (FunctorialResolution.MaxContactFunctoriality.lowerDimensionalFamily A T') heq (H.comap q) (H.comap q) HEq.rfl)
  exact Eq.mpr (congrArg (fun z => FunctorialResolution.IsPullbackBlowupSequence q z
    (FunctorialResolution.MaxContactReduction.reduceAlongHypersurface hinv T (FunctorialResolution.MaxContactFunctoriality.lowerDimensionalFamily A T) S
      H).toMarkedSequenceOfBlowups.toSequenceOfBlowups) hstepImpl) hmainImpl

theorem orderReductionHypotheses : OrderReduction.OrderReductionHypotheses_2.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact FunctorialResolution.OrderReductionCorrectness.existsMaxContactControlledTransforms.{u}
  · exact FunctorialResolution.OrderReductionCorrectness.xMemCenter
  · exact FunctorialResolution.OrderReductionCorrectness.objSpecEqAlgebraicGeometry
  · intro V W f hf hN hdim
    have : AlgebraicGeometry.Etale f := hf
    have : AlgebraicGeometry.IsLocallyNoetherian W := hN
    exact FunctorialResolution.schemeDim_le_of_etale f hdim
  · exact FunctorialResolution.OrderReductionCorrectness.isLocallyNoetherian_schemeAt
  · exact FunctorialResolution.OrderReductionCorrectness.liftingImpl.{u}
  · exact FunctorialResolution.OrderReductionCorrectness.le_of_support_subset_of_smooth
  · exact maxContactHypersurfacesEtaleEquivalent.{u}
  · exact FunctorialResolution.OrderReductionCorrectness.isStrictPullback
  · intro T hV Y q h hsmImpl hqc hq
    have : AlgebraicGeometry.Smooth h := hsmImpl
    have : AlgebraicGeometry.QuasiCompact q := hqc
    exact MarkedIdealWithBoundary.isAdmissible_pullbackAlong_of_smooth T hV Y q h hq

theorem maxContactCoverProperties : MaxContactCoverProperties.{u} :=
  FunctorialResolution.OrderReduction.maxContactCoverProperties_of_tunedSheafProperties.{u} tunedSheafProperties.{u} FunctorialResolution.dimensionNonincreasingAlongBlowups.{u}
    validPullbackAlongSmooth.{u}

theorem isBaseChangeInherited (P : ℕ → Prop) : IsBaseChangeInherited.{u} P := by
  unfold FunctorialResolution.IsBaseChangeInherited
  intro T L _ _ f hV hP hO hB
  have : CharZero T.base := f.charZero
  refine ⟨MarkedIdealWithBoundary.isAdmissible_baseChange T hV L f, ?_, ?_, ?_⟩
  · rw [MarkedIdealWithBoundary.dim_baseChange T hV L f]
    exact hP
  · intro y
    have hsmImpl : AlgebraicGeometry.Smooth T.objSpec := by
      cases hV
      assumption
    have := hsmImpl
    have key := FunctorialResolution.orderAt_comap_fieldBaseChange (k := T.base) (L := L) T.objSpec
      (CommRingCat.ofHom f) T.ideal y
    exact key.trans_le (hO _)
  · intro hft
    exact isBalanced_baseChange T hV L f hft (hB _)

theorem coverSequenceProperties_of_isBoundaryDivisorReduction (hinv : ComapIsoInvariance.{u}) (n : ℕ)
    (A : ℕ → PrincipalizationAssignment.{u}) (L : PrincipalizationAssignment.{u})
    (hdivImpl : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L) :
    MaxContactFunctoriality.MaxContactCoverProperties hinv (fun d => d ≤ n) A := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n → a ≤ n := fun _ _ hab hb => le_trans hab hb
  have hstar : MaxContactCoverProperties.{u} := maxContactCoverProperties
  have hinImpl : OrderReduction.OrderReductionHypotheses_2.{u} := orderReductionHypotheses
  have hopen : ∀ (k : Type u) [Field k], FunctorialResolution.OpenImmersionStability k :=
    fun k inst => @FunctorialResolution.openImmersionStability k inst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T h i hi
    exact FunctorialResolution.BoundarySeparationByMaxContact.center_coverMarkedBlowupData_ne_top hstar hinv (fun d => d ≤ n) hmono A L
      hdivImpl T h i hi
  · intro T h hmult i hi
    exact FunctorialResolution.BoundarySeparationByMaxContact.orderCertificate_coverMarkedBlowupData_of_mult_eq_one hstar hopen hinv
      (fun d => d ≤ n) hmono A L hdivImpl T h hmult i hi
  · intro T h
    exact FunctorialResolution.MaxContactCoverDescent.exists_isStrictPullback_coverMarkedSequence hstar hinImpl hinv
      (fun d => d ≤ n) hmono A L hdivImpl
      (isMaxContactInvariantBalancedTuned_of_tunedSheafProperties tunedSheafProperties.{u}) maxContactHypersurfaceSmoothPullback.{u} T h
  · intro T h hbdImpl hmult Y q e heiImpl _hq hD J hmult_7 hJImpl
    have : AlgebraicGeometry.IsClosedImmersion e := heiImpl
    exact FunctorialResolution.MaxContactCoverData.isStrictPullbackBlowupSeq_coverMarkedBlowupData_of_isSmoothDivisor hstar hinImpl hinv
      (fun d => d ≤ n) hmono A L hdivImpl T h hbdImpl hmult e hD J hJImpl
      (isAdmissible_withBoundary_ker_of_isSmoothDivisor T h.valid e hD)
  · intro T h
    exact FunctorialResolution.BoundarySeparationByMaxContact.orderAtLeastLocus_coverMarkedBlowupData_eq_empty hstar hinv (fun d => d ≤ n) hmono
      A L hdivImpl T h

theorem markingDescends (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) :
    MaxContactFunctoriality.MarkingDescends hinv P A := by
  unfold FunctorialResolution.MaxContactFunctoriality.MarkingDescends
  intro T h d hd
  have hvImpl : T.IsAdmissibleImpl := h.valid
  have hcz : CharZero T.base := by
    cases hvImpl
    assumption
  have hsmImpl : AlgebraicGeometry.Smooth T.objSpec := by
    cases hvImpl
    assumption
  have hlft : AlgebraicGeometry.LocallyOfFiniteType T.objSpec := hvImpl.locallyOfFiniteType
  have hsurj : AlgebraicGeometry.Surjective (FunctorialResolution.MaxContactCoverData.coverMapImpl T hvImpl) :=
    FunctorialResolution.MaxContactFunctoriality.coverMap_surjective tunedSheafProperties.{u} T h
  have hoi : FunctorialResolution.MaxContactFunctoriality.IsLocalIsomorphism
      (FunctorialResolution.MaxContactCoverData.coverMapImpl T hvImpl) :=
    FunctorialResolution.MaxContactOpenCover.isLocalIsomorphism_coverMap T hvImpl
  have hmult : 1 ≤ FunctorialResolution.MaxContactCoverData.tunedMult T := FunctorialResolution.one_le_tuningExponent T.mult
  have hstar : MaxContactCoverProperties.{u} := maxContactCoverProperties
  have hlev := FunctorialResolution.MaxContactFunctoriality.algebraicGeometryLeCoverBlowup hinv A hstar T h d hd
  have hmax : FunctorialResolution.MaxOrderEq T.ideal T.mult :=
    ⟨(FunctorialResolution.orderLE_iff T.ideal T.mult).2 h.orderLE, h.coSupport_nonempty⟩
  have key := FunctorialResolution.isMarked_balancedTunedIdeal_of_isStrictPullbackBlowupSeq hinv P A T h hoi hmult d hd hlev.1 hlev.2
    (fun D i hi =>
      FunctorialResolution.MaxContactFunctoriality.isLocalIsomorphism_map_coverBlowupSequence hinv A T h d D i hi)
  have htuned : FunctorialResolution.MaxContactCoverData.schemeIdealSheafData T hvImpl
      = FunctorialResolution.balancedTunedSheaf T.base T.objSpec T.ideal T.mult :=
    FunctorialResolution.MaxContactCoverData.balancedTunedIdeal_eq_balancedTunedSheaf T hvImpl
  have htm : FunctorialResolution.MaxContactCoverData.tunedMult T = FunctorialResolution.tuningExponent T.mult := rfl
  have key2Impl : d.IsMarked T.objSpec (FunctorialResolution.balancedTunedSheaf T.base T.objSpec T.ideal T.mult)
      (FunctorialResolution.tuningExponent T.mult) T.boundary := by
    rw [← htuned, ← htm]
    exact key
  exact ((tunedSheafProperties.{u}.isMarkedIffBalancedTunedSheaf T.base T.scheme T.objSpec T.ideal T.mult
    hvImpl.one_le_mult hmax T.boundary d).1).mpr key2Impl

private theorem coverFaithfullyFlat (P : ℕ → Prop) :
    MaxContactFunctoriality.CoverFaithfullyFlat.{u} P := by
  intro T h
  exact ⟨MaxContactFunctoriality.coverMap_surjective tunedSheafProperties.{u} T h,
    MaxContactFunctoriality.coverMap_flat T h⟩

private theorem pullback_snd_of_isStableUnderBaseChange
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hf : P f) :
    P (pullback.snd f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g) hf

private theorem pullback_fst_of_isStableUnderBaseChange
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hg : P g) :
    P (pullback.fst f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g).flip hg

theorem isStrictPullbackBlowupSeq_maxContact_baseChange
    (hinv : ComapIsoInvariance.{u}) (n : ℕ) (A : ℕ → PrincipalizationAssignment.{u})
    (L : PrincipalizationAssignment.{u})
    (hdivImpl : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E')
    (hV' : ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl)
    (hP' : ((T.baseChangeImpl K f).withBoundary E').dim ≤ n) :
    IsStrictPullbackBlowupSeq (pullback.fst T.objSpec (specMapOfFieldHom T.base K f))
      (MaxContactFunctoriality.maxContactPrincipalization hinv A
        ((T.baseChangeImpl K f).withBoundary E')).toSequenceOfBlowups
      (MaxContactFunctoriality.maxContactPrincipalization hinv A T).toSequenceOfBlowups := by
  have hcz : CharZero T.base := f.charZero
  have hsmImpl : AlgebraicGeometry.Smooth T.objSpec := by
    cases hV
    assumption
  have hflat0 : AlgebraicGeometry.Flat (specMapOfFieldHom T.base K f) := inferInstance
  have hflatImpl : AlgebraicGeometry.Flat
      (pullback.fst T.objSpec (specMapOfFieldHom T.base K f)) :=
    pullback_fst_of_isStableUnderBaseChange (P := @AlgebraicGeometry.Flat.{u}) _ _ hflat0
  have hordS : ∀ x : ↥((T.baseChangeImpl K f).withBoundary E').scheme,
      orderAt ((T.baseChangeImpl K f).withBoundary E').ideal x
        = orderAt T.ideal ((pullback.fst T.objSpec (specMapOfFieldHom T.base K f)) x) :=
    FunctorialResolution.orderAt_comap_fieldBaseChange T.objSpec (CommRingCat.ofHom f) T.ideal
  have hcsS : orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal
      ((T.baseChangeImpl K f).withBoundary E').mult
      = (pullback.fst T.objSpec (specMapOfFieldHom T.base K f)) ⁻¹' orderAtLeastLocus T.ideal T.mult :=
    FunctorialResolution.orderAtLeastLocus_comap_fieldBaseChange T.objSpec (CommRingCat.ofHom f) T.ideal T.mult
  have hordBound : ∀ x : ↥((T.baseChangeImpl K f).withBoundary E').scheme,
      orderAt ((T.baseChangeImpl K f).withBoundary E').ideal x
        ≤ ((((T.baseChangeImpl K f).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hordS x]
    exact hO _
  by_cases hemp : orderAtLeastLocus T.ideal T.mult = ∅
  · have hempS : orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal
        ((T.baseChangeImpl K f).withBoundary E').mult = ∅ := by
      rw [hcsS, hemp]
      exact Set.preimage_empty
    refine FunctorialResolution.IsStrictPullbackBlowupSeq.of_length_zeroImpl _ _ _ ?_ ?_
    · exact FunctorialResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
        ((T.baseChangeImpl K f).withBoundary E') hV' hP' hordBound hempS
    · exact FunctorialResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have hNeInProof : (orderAtLeastLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n) T := ⟨hP, hO, hNeInProof, hV⟩
    have hneS : (orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal
        ((T.baseChangeImpl K f).withBoundary E').mult).Nonempty := by
      rw [hcsS]
      exact Set.Nonempty.preimage hNeInProof
        (FunctorialResolution.OrderReductionFieldBaseChange.surjective_baseChange_fst T K f).1
    have hypS : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
        ((T.baseChangeImpl K f).withBoundary E') := ⟨hP', hordBound, hneS, hV'⟩
    have htrimv : (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T).IsAdmissibleImpl := maxContactFunctorialityDropTrivial.{u} T hV
    have hMaxContactFunctorialityIdentity : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n) (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) :=
      hyp.maxContactFunctorialityDropTrivial maxContactFunctorialityDropTrivial.{u}
    have htrEq : FunctorialResolution.MaxContactReduction.dropTrivialBoundary ((T.baseChangeImpl K f).withBoundary E')
        = (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T).baseChangeImpl K
            (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f) :=
      FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundary_withBoundary_baseChange T K f E' hE
    have hypA : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
        ((FunctorialResolution.MaxContactReduction.dropTrivialBoundary T).baseChangeImpl K
          (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) := by
      rw [← htrEq]
      exact hypS.maxContactFunctorialityDropTrivial maxContactFunctorialityDropTrivial.{u}
    have hHAIdentity_2 : ((FunctorialResolution.MaxContactReduction.dropTrivialBoundary T).baseChangeImpl K
        (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)).IsAdmissibleImpl := hypA.valid
    have hDv : (FunctorialResolution.MaxContactCoverData.coverTriple
        ((FunctorialResolution.MaxContactReduction.dropTrivialBoundary T).baseChangeImpl K
          (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hHAIdentity_2).IsAdmissibleImpl :=
      FunctorialResolution.BoundarySeparationByMaxContact.isAdmissible_coverTriple maxContactCoverProperties (fun d => d ≤ n) _ hypA
    have hcoverAdm : (FunctorialResolution.MaxContactCoverData.coverTriple (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T)
        htrimv).IsAdmissibleImpl :=
      FunctorialResolution.BoundarySeparationByMaxContact.isAdmissible_coverTriple maxContactCoverProperties (fun d => d ≤ n) _ hMaxContactFunctorialityIdentity
    have hCbcv : ((FunctorialResolution.MaxContactCoverData.coverTriple (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T)
        htrimv).baseChangeImpl K
          (FunctorialResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).IsAdmissibleImpl :=
      MarkedIdealWithBoundary.isAdmissible_baseChange _ hcoverAdm K
        (FunctorialResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
          (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))
    have hnDImpl : AlgebraicGeometry.IsNoetherian
        (FunctorialResolution.MaxContactCoverData.coverTriple
          ((FunctorialResolution.MaxContactReduction.dropTrivialBoundary T).baseChangeImpl K
            (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hHAIdentity_2).scheme := hDv.isNoetherianImpl
    have hnCImpl : AlgebraicGeometry.IsNoetherian
        ((FunctorialResolution.MaxContactCoverData.coverTriple (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).baseChangeImpl K
          (FunctorialResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).scheme := hCbcv.isNoetherianImpl
    have hqcCover : AlgebraicGeometry.QuasiCompact
        (FunctorialResolution.MaxContactCoverData.coverMapImpl
          ((FunctorialResolution.MaxContactReduction.dropTrivialBoundary T).baseChangeImpl K
            (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hHAIdentity_2) := by
      constructor
      intro U hU hU2Impl
      have hns : TopologicalSpace.NoetherianSpace
          ↥(FunctorialResolution.MaxContactCoverData.coverTriple
            ((FunctorialResolution.MaxContactReduction.dropTrivialBoundary T).baseChangeImpl K
              (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hHAIdentity_2).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have hqcCbc : AlgebraicGeometry.QuasiCompact
        ((FunctorialResolution.MaxContactCoverData.coverTriple (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).baseChangeImpl K
          (FunctorialResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).objSpec := by
      constructor
      intro U hU hU2Impl
      have hns : TopologicalSpace.NoetherianSpace
          ↥((FunctorialResolution.MaxContactCoverData.coverTriple (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T)
              htrimv).baseChangeImpl K
            (FunctorialResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
              (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have hqcSnd : AlgebraicGeometry.QuasiCompact
        (pullback.snd
          (FunctorialResolution.MaxContactCoverData.coverMapImpl
            ((FunctorialResolution.MaxContactReduction.dropTrivialBoundary T).baseChangeImpl K
              (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hHAIdentity_2)
          (FunctorialResolution.OrderReductionFieldBaseChange.coverBaseChangeMap (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))) :=
      pullback_snd_of_isStableUnderBaseChange (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
        hqcCover
    have hetSnd : AlgebraicGeometry.Etale
        (pullback.snd
          (FunctorialResolution.MaxContactCoverData.coverMapImpl
            ((FunctorialResolution.MaxContactReduction.dropTrivialBoundary T).baseChangeImpl K
              (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hHAIdentity_2)
          (FunctorialResolution.OrderReductionFieldBaseChange.coverBaseChangeMap (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))) :=
      pullback_snd_of_isStableUnderBaseChange (P := @AlgebraicGeometry.Etale.{u}) _ _
        inferInstance
    have hdimChart : ((FunctorialResolution.MaxContactCoverData.coverTriple (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T)
        htrimv).baseChangeImpl K
          (FunctorialResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).dim ≤ (T.baseChangeImpl K f).dim := by
      rw [MarkedIdealWithBoundary.dim_baseChange _ hcoverAdm, MarkedIdealWithBoundary.dim_baseChange T hV]
      have h1 := FunctorialResolution.MaxContactOpenCover.krullDimSuccLeDim (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv
      rw [FunctorialResolution.MaxContactReduction.dropTrivialBoundary_dim] at h1
      exact h1
    have hdimQ := FunctorialResolution.schemeDim_le_of_etale
      (pullback.snd
        (FunctorialResolution.MaxContactCoverData.coverMapImpl
          ((FunctorialResolution.MaxContactReduction.dropTrivialBoundary T).baseChangeImpl K
            (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hHAIdentity_2)
        (FunctorialResolution.OrderReductionFieldBaseChange.coverBaseChangeMap (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
          (FunctorialResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)))
      hCbcv.topologicalKrullDim_lt_top
    exact FunctorialResolution.OrderReductionFieldBaseChange.isStrictPullbackBlowupSeq_baseChange_withBoundary
      maxContactCoverProperties orderReductionHypotheses (isMaxContactInvariantBalancedTuned_of_tunedSheafProperties tunedSheafProperties.{u})
      maxContactHypersurfaceSmoothPullback.{u} derivIdealSheafIterate_comm_baseChange.{u} validBaseChange.{u} orderAtBaseChangeEq.{u}
      FunctorialResolution.OrderReductionFieldBaseChange.maxContactHypersurfaceBaseChange.{u} hinv (fun d => d ≤ n)
      (fun _ _ hab hb => le_trans hab hb) A L hdivImpl (isBaseChangeInherited (fun d => d ≤ n))
      (coverSequenceProperties_of_isBoundaryDivisorReduction hinv n A L hdivImpl) (markingDescends hinv (fun d => d ≤ n) A)
      (coverFaithfullyFlat (fun d => d ≤ n)) maxContactFunctorialityDropTrivial.{u} forall_isMarked_of_isMarked_dropTrivialBoundary.{u}
      T hV hP hO K f E' hE hV' hP' hdimChart
      (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ hqcSnd hqcCbc)
      (le_trans hdimQ hdimChart)

private theorem center_maxContact_ne_top
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u})
    (hsfImpl : MaxContactFunctoriality.MaxContactCoverProperties hinv P A)
    (hmdImpl : MaxContactFunctoriality.MarkingDescends hinv P A)
    (S : MarkedIdealWithBoundary.{u}) (hS : MaxContactFunctoriality.OrderReductionHypotheses P S) :
    ∀ i < (MaxContactFunctoriality.maxContactPrincipalization hinv A S).toSequenceOfBlowups.length,
      (MaxContactFunctoriality.maxContactPrincipalization hinv A S).toSequenceOfBlowups.center i ≠ ⊤ := by
  obtain ⟨d, hpb, heq⟩ :=
    FunctorialResolution.MaxContactFunctoriality.exists_isStrictPullback_cover_dropTrivialBoundary hsfImpl hmdImpl maxContactFunctorialityDropTrivial.{u}
      forall_isMarked_of_isMarked_dropTrivialBoundary.{u} S hS
  rw [heq]
  exact hpb.center_ne_top_of_forall_center_ne_top
    (hsfImpl.center_ne_top _ (hS.maxContactFunctorialityDropTrivial maxContactFunctorialityDropTrivial.{u}))

theorem maxContact_baseChange_isPullbackBlowupSequence
    (hinv : ComapIsoInvariance.{u}) (n : ℕ) (A : ℕ → PrincipalizationAssignment.{u})
    (L : PrincipalizationAssignment.{u})
    (hdivImpl : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChangeImpl K f).scheme.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChangeImpl K f).boundary E')
    (hV' : ((T.baseChangeImpl K f).withBoundary E').IsAdmissibleImpl)
    (hP' : ((T.baseChangeImpl K f).withBoundary E').dim ≤ n)
    (hO' : ∀ x : ↥((T.baseChangeImpl K f).withBoundary E').scheme,
      orderAt ((T.baseChangeImpl K f).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) :
    IsPullbackBlowupSequence (pullback.fst T.objSpec (specMapOfFieldHom T.base K f))
      (MaxContactFunctoriality.maxContactPrincipalization hinv A
        ((T.baseChangeImpl K f).withBoundary E')).toSequenceOfBlowups
      (MaxContactFunctoriality.maxContactPrincipalization hinv A T).toSequenceOfBlowups := by
  have hstrict := isStrictPullbackBlowupSeq_maxContact_baseChange hinv n A L hdivImpl T hV hP hO K f
    E' hE hV' hP'
  have hmult : ((T.baseChangeImpl K f).withBoundary E').mult = T.mult := by
    rw [MarkedIdealWithBoundary.withBoundary_mult, MarkedIdealWithBoundary.baseChange_mult]
  have hideal_2 : ((T.baseChangeImpl K f).withBoundary E').ideal
      = T.ideal.comap (pullback.fst T.objSpec (specMapOfFieldHom T.base K f)) := by
    rw [MarkedIdealWithBoundary.withBoundary_ideal, MarkedIdealWithBoundary.baseChange_ideal]
  have hO2 : ∀ x : ↥((T.baseChangeImpl K f).withBoundary E').scheme,
      orderAt ((T.baseChangeImpl K f).withBoundary E').ideal x
        ≤ ((((T.baseChangeImpl K f).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hmult]
    exact hO' x
  by_cases hemp : FunctorialResolution.orderAtLeastLocus ((T.baseChangeImpl K f).withBoundary E').ideal
      ((T.baseChangeImpl K f).withBoundary E').mult = ∅
  · have hlen' : (MaxContactFunctoriality.maxContactPrincipalization hinv A
        ((T.baseChangeImpl K f).withBoundary E')).length = 0 :=
      FunctorialResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
        ((T.baseChangeImpl K f).withBoundary E') hV' hP' hO2 hemp
    have hemp2 : FunctorialResolution.orderAtLeastLocus
        (T.ideal.comap (pullback.fst T.objSpec (specMapOfFieldHom T.base K f))) T.mult = ∅ := by
      rw [hideal_2, hmult] at hemp
      exact hemp
    have : AlgebraicGeometry.Surjective (pullback.fst T.objSpec (specMapOfFieldHom T.base K f)) :=
      FunctorialResolution.OrderReductionFieldBaseChange.surjective_baseChange_fst T K f
    have hempT : FunctorialResolution.orderAtLeastLocus T.ideal T.mult = ∅ :=
      FunctorialResolution.orderAtLeastLocus_eq_empty_of_comap_eq_empty
        (pullback.fst T.objSpec (specMapOfFieldHom T.base K f)) T.ideal T.mult hemp2
    have hlen : (MaxContactFunctoriality.maxContactPrincipalization hinv A T).length = 0 :=
      FunctorialResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A T hV hP hO
        hempT
    exact FunctorialResolution.isPullback_of_length_eq_zero_of_length_eq_zero _ _ _ hlen' hlen
  · have hhyp' : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
        ((T.baseChangeImpl K f).withBoundary E') :=
      ⟨hP', hO2, Set.nonempty_iff_ne_empty.mpr hemp, hV'⟩
    have hct := center_maxContact_ne_top hinv (fun d => d ≤ n) A
      (coverSequenceProperties_of_isBoundaryDivisorReduction hinv n A L hdivImpl) (markingDescends hinv (fun d => d ≤ n) A)
      ((T.baseChangeImpl K f).withBoundary E') hhyp'
    exact (hstrict.isPullbackSequenceOfBlowups_withoutIsoBlowups).of_isomorphic
      (FunctorialResolution.SequenceOfBlowups.withoutIsoBlowups_isomorphic_self _ hct)

private theorem nontrivialPart_idem {X : Scheme.{u}} (L : List X.IdealSheafData) :
    FunctorialResolution.MarkedIdealWithBoundary.nontrivialPart (FunctorialResolution.MarkedIdealWithBoundary.nontrivialPart L)
      = FunctorialResolution.MarkedIdealWithBoundary.nontrivialPart L := by
  simp [FunctorialResolution.MarkedIdealWithBoundary.nontrivialPart, List.filter_filter]

private theorem sameNontrivialBoundary_removeUnitIdeals {X : Scheme.{u}} (L : List X.IdealSheafData) :
    FunctorialResolution.MarkedIdealWithBoundary.SameNontrivialBoundary (FunctorialResolution.MaxContactFunctoriality.removeUnitIdeals L) L := by
  rw [FunctorialResolution.MarkedIdealWithBoundary.sameNontrivialBoundary_iff, removeUnitIdeals_eq_nontrivialPart]
  exact nontrivialPart_idem L

private theorem isAdmissible_withBoundary_of_sameNontrivialBoundary (S : FunctorialResolution.MarkedIdealWithBoundary.{u})
    (E F : List S.scheme.IdealSheafData)
    (hV : (S.withBoundary E).IsAdmissibleImpl)
    (hFE : FunctorialResolution.MarkedIdealWithBoundary.SameNontrivialBoundary F E) :
    (S.withBoundary F).IsAdmissibleImpl := by
  have hEF : FunctorialResolution.MarkedIdealWithBoundary.SameNontrivialBoundary E F := hFE.symm
  have h2 : ((S.withBoundary E).withBoundary F).IsAdmissibleImpl := by
    apply FunctorialResolution.MarkedIdealWithBoundary.validOfSameNontrivialBoundary <;> assumption
  exact h2

theorem maxContact_isPullback_of_smooth_of_orderAt_le_mult
    (hinv : ComapIsoInvariance.{u}) (n : ℕ) (A : ℕ → PrincipalizationAssignment.{u})
    (L : PrincipalizationAssignment.{u})
    (hdivImpl : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L)
    (hshift : IsBoundaryPositionInvariant (fun d => d ≤ n) A)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissibleImpl) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.objSpec = q)
    (E' : List Y.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E')
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissibleImpl)
    (hP' : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hO' : ∀ x : ↥((T.pullbackAlong Y q h).withBoundary E').scheme,
      orderAt ((T.pullbackAlong Y q h).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) :
    IsPullbackBlowupSequence h
      (MaxContactFunctoriality.maxContactPrincipalization hinv A
        ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups
      (MaxContactFunctoriality.maxContactPrincipalization hinv A T).toSequenceOfBlowups := by
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have hsmImpl : AlgebraicGeometry.Smooth T.objSpec := by
    cases hV
    assumption
  have hflatImpl : AlgebraicGeometry.Flat h := inferInstance
  have hidS : ((T.pullbackAlong Y q h).withBoundary E').ideal = T.ideal.comap h :=
    (FunctorialResolution.MarkedIdealWithBoundary.withBoundary_ideal (T.pullbackAlong Y q h) E').trans
      (FunctorialResolution.MarkedIdealWithBoundary.pullbackAlong_ideal T Y q h)
  have hmultS : ((T.pullbackAlong Y q h).withBoundary E').mult = T.mult :=
    (FunctorialResolution.MarkedIdealWithBoundary.withBoundary_mult (T.pullbackAlong Y q h) E').trans
      (FunctorialResolution.MarkedIdealWithBoundary.pullbackAlong_mult T Y q h)
  have hordBound : ∀ x : ↥((T.pullbackAlong Y q h).withBoundary E').scheme,
      orderAt ((T.pullbackAlong Y q h).withBoundary E').ideal x
        ≤ ((((T.pullbackAlong Y q h).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hmultS]
    exact hO' x
  have hvan : FunctorialResolution.MaxContactFunctoriality.TrivialOnEmptyOrderLocus hinv (fun d => d ≤ n) A := by
    unfold FunctorialResolution.MaxContactFunctoriality.TrivialOnEmptyOrderLocus
    intros
    apply FunctorialResolution.MaxContactFunctoriality.isPullback_of_orderAtLeastLocus_comap_eq_empty hinv
      (fun d => d ≤ n) A
    all_goals assumption
  by_cases hemp : orderAtLeastLocus T.ideal T.mult = ∅
  · have hempS : orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal
        ((T.pullbackAlong Y q h).withBoundary E').mult = ∅ := by
      rw [hidS, hmultS]
      exact FunctorialResolution.MaxContactFunctoriality.orderAtLeastLocusEqEmpty T hV h hemp
    refine FunctorialResolution.isPullback_of_length_eq_zero_of_length_eq_zero h _ _ ?_ ?_
    · exact FunctorialResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
        ((T.pullbackAlong Y q h).withBoundary E') hV' hP' hordBound hempS
    · exact FunctorialResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have hNeInProof : (orderAtLeastLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : FunctorialResolution.MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n) T := ⟨hP, hO, hNeInProof, hV⟩
    by_cases hempS : orderAtLeastLocus (T.ideal.comap h) T.mult = ∅
    · have hempS' : orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal
          ((T.pullbackAlong Y q h).withBoundary E').mult = ∅ := by
        rw [hidS, hmultS]
        exact hempS
      have hz : (MaxContactFunctoriality.maxContactPrincipalization hinv A
          ((T.pullbackAlong Y q h).withBoundary E')).length = 0 :=
        FunctorialResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
          ((T.pullbackAlong Y q h).withBoundary E') hV' hP' hordBound hempS'
      exact FunctorialResolution.MaxContactFunctoriality.isPullback_of_orderAtLeastLocus_comap_eq_empty hinv
        (fun d => d ≤ n) A T hyp Y h
        (MaxContactFunctoriality.maxContactPrincipalization hinv A
          ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups hz hempS
    · have hneS : (orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal
          ((T.pullbackAlong Y q h).withBoundary E').mult).Nonempty := by
        rw [hidS, hmultS]
        exact Set.nonempty_iff_ne_empty.mpr hempS
      have hMaxContactFunctorialityGt : FunctorialResolution.MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
          ((T.pullbackAlong Y q h).withBoundary E') := ⟨hP', hordBound, hneS, hV'⟩
      have htrimv : (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T).IsAdmissibleImpl := maxContactFunctorialityDropTrivial.{u} T hV
      have hpbv : (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E').IsAdmissibleImpl := by
        unfold FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback
        exact isAdmissible_withBoundary_of_sameNontrivialBoundary (T.pullbackAlong Y q h) E'
          (FunctorialResolution.MaxContactFunctoriality.removeUnitIdeals E') hV' (sameNontrivialBoundary_removeUnitIdeals E')
      have hMaxContactFunctorialityGt_2 : FunctorialResolution.MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
          (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') :=
        ⟨hP', hordBound, hneS, hpbv⟩
      have hMaxContactFunctorialityIdentity : FunctorialResolution.MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
          (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) := hyp.maxContactFunctorialityDropTrivial maxContactFunctorialityDropTrivial.{u}
      have hcoverAdm : (FunctorialResolution.MaxContactCoverData.coverTriple
          (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).IsAdmissibleImpl :=
        FunctorialResolution.BoundarySeparationByMaxContact.isAdmissible_coverTriple maxContactCoverProperties (fun d => d ≤ n) _ hMaxContactFunctorialityIdentity
      have hPv : (FunctorialResolution.MaxContactCoverData.coverTriple
          (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv).IsAdmissibleImpl :=
        FunctorialResolution.BoundarySeparationByMaxContact.isAdmissible_coverTriple maxContactCoverProperties (fun d => d ≤ n) _ hMaxContactFunctorialityGt_2
      have hnCImpl : AlgebraicGeometry.IsNoetherian
          (FunctorialResolution.MaxContactCoverData.coverTriple
            (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).scheme := hcoverAdm.isNoetherianImpl
      have hnPImpl : AlgebraicGeometry.IsNoetherian
          (FunctorialResolution.MaxContactCoverData.coverTriple
            (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv).scheme :=
        hPv.isNoetherianImpl
      have hnPt : AlgebraicGeometry.IsNoetherian
          (FunctorialResolution.MaxContactCoverData.chosenCoverData
            (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv).disjointUnionImpl :=
        hPv.isNoetherianImpl
      have hlnPt : AlgebraicGeometry.IsLocallyNoetherian
          (FunctorialResolution.MaxContactCoverData.chosenCoverData
            (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv).disjointUnionImpl :=
        inferInstance
      have hqcStruct : AlgebraicGeometry.QuasiCompact
          (FunctorialResolution.MaxContactCoverData.coverTriple
            (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).objSpec := by
        constructor
        intro U hU hU2Impl
        have hns : TopologicalSpace.NoetherianSpace
            ↥(FunctorialResolution.MaxContactCoverData.coverTriple
              (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).scheme := inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have hqcf : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.CategoryStruct.comp
            (FunctorialResolution.MaxContactCoverData.coverMapImpl
              (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv) h) := by
        constructor
        intro U hU hU2Impl
        have hns : TopologicalSpace.NoetherianSpace
            ↥(FunctorialResolution.MaxContactCoverData.coverTriple
              (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv).scheme :=
          inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have hqcSnd : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.Limits.pullback.snd
            (CategoryTheory.CategoryStruct.comp
              (FunctorialResolution.MaxContactCoverData.coverMapImpl
                (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv) h)
            (FunctorialResolution.MaxContactCoverData.coverMapImpl (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv)) :=
        pullback_snd_of_isStableUnderBaseChange (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
          hqcf
      have hetFst : AlgebraicGeometry.Etale
          (CategoryTheory.Limits.pullback.fst
            (CategoryTheory.CategoryStruct.comp
              (FunctorialResolution.MaxContactCoverData.coverMapImpl
                (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv) h)
            (FunctorialResolution.MaxContactCoverData.coverMapImpl (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv)) :=
        pullback_fst_of_isStableUnderBaseChange (P := @AlgebraicGeometry.Etale.{u}) _ _
          (FunctorialResolution.MaxContactCoverData.etale_coverMap_of_isAdmissible (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv)
      have hdimQ := FunctorialResolution.schemeDim_le_of_etale
        (CategoryTheory.Limits.pullback.fst
          (CategoryTheory.CategoryStruct.comp
            (FunctorialResolution.MaxContactCoverData.coverMapImpl
              (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv) h)
          (FunctorialResolution.MaxContactCoverData.coverMapImpl (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv))
        hPv.topologicalKrullDim_lt_top
      have hdimTrim : (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E').dim
          = (T.pullbackAlong Y q h).dim := rfl
      have hdimfp : FunctorialResolution.krullDimSucc
          (CategoryTheory.Limits.pullback
            (CategoryTheory.CategoryStruct.comp
              (FunctorialResolution.MaxContactCoverData.coverMapImpl
                (FunctorialResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv) h)
            (FunctorialResolution.MaxContactCoverData.coverMapImpl (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T) htrimv))
          ≤ (T.pullbackAlong Y q h).dim := by
        refine le_trans hdimQ ?_
        refine le_trans (FunctorialResolution.MaxContactOpenCover.krullDimSuccLeDim _ hpbv) ?_
        exact le_of_eq hdimTrim
      exact FunctorialResolution.MaxContactFunctoriality.maxContactPrincipalization_isPullbackBlowupSequence_of_smooth
        hinv (fun d => d ≤ n) (fun _ _ hab hb => le_trans hab hb) A L hdivImpl hshift
        maxContactCoverProperties orderReductionHypotheses (isMaxContactInvariantBalancedTuned_of_tunedSheafProperties tunedSheafProperties.{u})
        maxContactHypersurfaceSmoothPullback.{u} (separateBoundary_pullback_of_smooth hinv (fun d => d ≤ n) A) hvan
        (coverSequenceProperties_of_isBoundaryDivisorReduction hinv n A L hdivImpl) (markingDescends hinv (fun d => d ≤ n) A)
        (coverFaithfullyFlat (fun d => d ≤ n)) maxContactFunctorialityDropTrivial.{u} forall_isMarked_of_isMarked_dropTrivialBoundary.{u}
        T hV hP hO q h hq E' hE hV' hP' htrimv hpbv
        (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ hqcSnd hqcStruct)
        hdimfp

theorem descentProperties_of_isBoundaryDivisorReduction (hinv : ComapIsoInvariance.{u}) (n : ℕ)
    (A : ℕ → PrincipalizationAssignment.{u}) (L : PrincipalizationAssignment.{u})
    (hdivImpl : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L)
    (hshift : IsBoundaryPositionInvariant (fun d => d ≤ n) A) :
    MaxContactFunctoriality.DescentHypotheses hinv (fun d => d ≤ n) A L := by
  have hstar : MaxContactCoverProperties.{u} := maxContactCoverProperties
  have hCoverSeq : MaxContactFunctoriality.MaxContactCoverProperties hinv (fun d => d ≤ n) A :=
    coverSequenceProperties_of_isBoundaryDivisorReduction hinv n A L hdivImpl
  have hmdImpl : MaxContactFunctoriality.MarkingDescends hinv (fun d => d ≤ n) A :=
    markingDescends hinv (fun d => d ≤ n) A
  refine ⟨tunedSheafProperties.{u}.isMarkedIffBalancedTunedSheaf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro k hfkImpl W' W p g hg hsurj N μ Mem Z hcert
    exact @FunctorialResolution.orderCertificate_of_comap_of_isLocalIsomorphism (fun K inst => @FunctorialResolution.openImmersionStability K inst)
      orderCertificateLocalToGlobal.{u} k hfkImpl W W' p g hg hsurj N μ Mem Z hcert
  · intro T hV hP hO K hfK hcKImpl f E' hE hV' hP' hO'
    exact @maxContact_baseChange_isPullbackBlowupSequence hinv n A L hdivImpl T hV hP hO K hfK hcKImpl f E'
      hE hV' hP' hO'
  · intro T hV hP hO K hfK hcKImpl f E' hE hV' hP' pullbackAlong_2
    exact @isStrictPullbackBlowupSeq_maxContact_baseChange hinv n A L hdivImpl T hV hP hO K hfK hcKImpl f
      E' hE hV' hP'
  · intro T h dbImpl D i hi
    exact FunctorialResolution.MaxContactFunctoriality.isLocalIsomorphism_map_coverBlowupSequence hinv A T h dbImpl D i hi
  · intro T h dbImpl hd
    exact FunctorialResolution.MaxContactFunctoriality.algebraicGeometryLeCoverBlowup hinv A hstar T h dbImpl hd
  · intro T h dbImpl hd
    have hvImpl : T.IsAdmissibleImpl := h.valid
    have hcz : CharZero T.base := by
      cases hvImpl
      assumption
    have hsmImpl : AlgebraicGeometry.Smooth T.objSpec := by
      cases hvImpl
      assumption
    have hlft : AlgebraicGeometry.LocallyOfFiniteType T.objSpec := hvImpl.locallyOfFiniteType
    have hsurj : AlgebraicGeometry.Surjective (FunctorialResolution.MaxContactCoverData.coverMapImpl T hvImpl) :=
      FunctorialResolution.MaxContactFunctoriality.coverMap_surjective tunedSheafProperties.{u} T h
    have hoi : FunctorialResolution.MaxContactFunctoriality.IsLocalIsomorphism
        (FunctorialResolution.MaxContactCoverData.coverMapImpl T hvImpl) :=
      FunctorialResolution.MaxContactOpenCover.isLocalIsomorphism_coverMap T hvImpl
    have hmult : 1 ≤ FunctorialResolution.MaxContactCoverData.tunedMult T := FunctorialResolution.one_le_tuningExponent T.mult
    have hlev := FunctorialResolution.MaxContactFunctoriality.algebraicGeometryLeCoverBlowup hinv A hstar T h dbImpl hd
    exact FunctorialResolution.isMarked_balancedTunedIdeal_of_isStrictPullbackBlowupSeq hinv (fun d => d ≤ n) A T h hoi hmult dbImpl hd hlev.1 hlev.2
      (fun D i hi =>
        FunctorialResolution.MaxContactFunctoriality.isLocalIsomorphism_map_coverBlowupSequence hinv A T h dbImpl D i hi)
  · intro T hV dbImpl I m hm
    exact isMarked_of_isMarked_dropTrivialBoundary T hV dbImpl I m hm
  · intro T hV hO s i hi x
    exact FunctorialResolution.MaxContactFunctoriality.orderAtLeMult_2 hstar T hV hO s i hi x
  · intro T hV hP hO Y q g hsmg hq E' hE hV' hP' hO'
    exact @maxContact_isPullback_of_smooth_of_orderAt_le_mult hinv n A L hdivImpl hshift T hV hP hO Y q g hsmg
      hq E' hE hV' hP' hO'
  · intro T hV hP hO Y q g hsmg hsjg hq E' hE hV' hP' hO'
    have hpb := @maxContact_isPullback_of_smooth_of_orderAt_le_mult hinv n A L hdivImpl hshift T hV hP hO Y q g
      hsmg hq E' hE hV' hP' hO'
    refine @FunctorialResolution.IsPullbackBlowupSequence.isStrictPullback_of_surjective _ _ _ hsjg _ _ hpb ?_
    intro i hi
    by_cases hemp : FunctorialResolution.orderAtLeastLocus T.ideal T.mult = ∅
    · exfalso
      have hlen : (FunctorialResolution.MaxContactFunctoriality.maxContactPrincipalization hinv A T).toSequenceOfBlowups.length = 0 :=
        FunctorialResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A T hV hP hO
          hemp
      omega
    · have hNeInProof : (FunctorialResolution.orderAtLeastLocus T.ideal T.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hemp
      have hyp : FunctorialResolution.MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n) T := ⟨hP, hO, hNeInProof, hV⟩
      obtain ⟨ddImpl, hdd, heq⟩ :=
        FunctorialResolution.MaxContactFunctoriality.exists_isStrictPullback_cover_dropTrivialBoundary hCoverSeq hmdImpl maxContactFunctorialityDropTrivial.{u}
          forall_isMarked_of_isMarked_dropTrivialBoundary.{u} T hyp
      rw [heq] at hi ⊢
      refine hdd.center_ne_top_of_forall_center_ne_top ?_ i hi
      intro l hl
      exact hCoverSeq.center_ne_top (FunctorialResolution.MaxContactReduction.dropTrivialBoundary T)
        (hyp.maxContactFunctorialityDropTrivial maxContactFunctorialityDropTrivial.{u}) l hl
  · intro T h
    exact FunctorialResolution.MaxContactFunctoriality.coverMap_flat T h
  · intro T h
    exact FunctorialResolution.MaxContactFunctoriality.coverMap_surjective tunedSheafProperties.{u} T h
  · intro T hV Y q e heiImpl hq J hJImpl ε hε
    exact @FunctorialResolution.MaxContactFunctoriality.isAdmissible_and_dim_eq_withSchemeIdealBoundary_ker T hV Y q e heiImpl hq J hJImpl ε hε
  · intro T hvImpl hm
    exact FunctorialResolution.MaxContactFunctoriality.balancedTunedIdeal_eq_of_mult_eq_one T hvImpl hm
  · exact maxContactFunctorialityDropTrivial.{u}
  · intro T hV hAddNeZero_6 Y q e heiImpl _hq hD
    exact @isAdmissible_withBoundary_ker_of_isSmoothDivisor T hV Y e heiImpl hD

theorem isOrderReductionGtMaxContact (hinv : ComapIsoInvariance.{u}) (n : ℕ)
    (A : ℕ → PrincipalizationAssignment.{u}) (L L' : PrincipalizationAssignment.{u})
    (hlowImpl : IsMaxOrderReduction (fun d => d < n) L L')
    (hdivImpl : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L)
    (hshift : IsBoundaryPositionInvariant (fun d => d ≤ n) A) :
    IsOrderReduction (fun d => d ≤ n) (MaxContactFunctoriality.maxContactPrincipalization hinv A) L :=
  FunctorialResolution.MaxContactFunctoriality.isOrderReductionGtMaxContact hinv n A L L' hlowImpl hdivImpl
    (coverSequenceProperties_of_isBoundaryDivisorReduction hinv n A L hdivImpl)
    (descentProperties_of_isBoundaryDivisorReduction hinv n A L hdivImpl hshift)

theorem isOrderReduction_orderFamily_of_strictTransformIsBlowup
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    ∀ (n : ℕ) (A : ℕ → PrincipalizationAssignment.{u}) (L L' : PrincipalizationAssignment.{u}),
      IsMaxOrderReduction (fun d => d < n) L L' →
      (∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L) →
      IsBoundaryPositionInvariant (fun d => d ≤ n) A →
      IsOrderReduction (fun d => d ≤ n) ((canonicalAlgorithmRules hres).orderFamily A) L := by
  intro n A L L' hlowImpl hdivImpl hshift
  have h : IsOrderReduction (fun d => d ≤ n)
      (MaxContactFunctoriality.maxContactPrincipalization comapIsoInvariance.{u} A) L :=
    isOrderReductionGtMaxContact comapIsoInvariance.{u} n A L L' hlowImpl hdivImpl hshift
  have heq : (canonicalAlgorithmRules hres).orderFamily A
      = MaxContactFunctoriality.maxContactPrincipalization comapIsoInvariance.{u} A := by
    funext T
    rfl
  rw [heq]
  exact h

theorem principalizationAssignmentGtIs
    (hres : StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    ∀ (n : ℕ) (A : ℕ → PrincipalizationAssignment.{u}) (L L' : PrincipalizationAssignment.{u}),
      IsMaxOrderReduction (fun d => d < n) L L' →
      (∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L) →
      IsBoundaryPositionInvariant (fun d => d ≤ n) A →
      IsOrderReduction (fun d => d ≤ n) ((canonicalAlgorithmRules hres).orderFamily A) L :=
  isOrderReduction_orderFamily_of_strictTransformIsBlowup hres
