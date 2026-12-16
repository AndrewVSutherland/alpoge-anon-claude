import Mathlib
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.StrictTransforms.AwayCoordGenEquivMvPolynomial
import R.ResolutionOfSingularities.EtaleCoordinates.EtaleChartExistence
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderPullback
import R.ResolutionOfSingularities.EtaleCoordinates.DerivativeIdealSheafSmoothPullback
import R.BlowupsOfSchemes.BlowupSequences.DisjointUnionOfOpens
import R.ResolutionOfSingularities.OrderReduction.IsMaxContactHypersurface
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactIdeal
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.CoverMapSurjective
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.MaxContactCover
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

private theorem comapEtale_map_comp_affineSpaceFinToSpec {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) {U : Y.Opens} {n : ℕ}
    (c : EtaleChart q U n) :
    (morphismRestrict g U ≫ c.map) ≫ affineSpaceFinToSpec k n =
      AlgebraicGeometry.Scheme.Opens.ι ((TopologicalSpace.Opens.map g.base).obj U) ≫ (g ≫ q) := by
  rw [Category.assoc, c.comp_struct, ← Category.assoc, morphismRestrict_ι, Category.assoc]

private theorem etale_comapEtale_map {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : EtaleChart q U n) :
    AlgebraicGeometry.Etale (morphismRestrict g U ≫ c.map) := by
  have := c.isEtale
  infer_instance

def EtaleChart.comapEtale {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : EtaleChart q U n) :
    EtaleChart (g ≫ q) ((TopologicalSpace.Opens.map g.base).obj U) n where
  map := morphismRestrict g U ≫ c.map
  comp_struct := comapEtale_map_comp_affineSpaceFinToSpec g c
  isEtale := etale_comapEtale_map g c

@[simp] theorem EtaleChart.comapEtale_map {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : EtaleChart q U n) :
    (EtaleChart.comapEtale g c).map = morphismRestrict g U ≫ c.map := rfl

def idealSheafData_7 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) : Y.IdealSheafData :=
  sSup {J : Y.IdealSheafData | J.comap f ≤ I}

private theorem imageIdealSheafIdentity {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    idealSheafData_7 f I = imageIdealSheaf f I :=
  le_antisymm (sSup_le fun _ hJImpl => Scheme.IdealSheafData.le_map_iff_comap_le.mpr hJImpl)
    (le_sSup (Scheme.IdealSheafData.comap_map_le I f))

theorem maxContactCoverDataIdentity_4 (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    MaxContactCoverData.coverMaxContactIdeal T hvImpl =
      ⨅ i : (MaxContactCoverData.chosenCoverData T hvImpl).idx,
        idealSheafData_7 (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) ((MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i) := by
  have h : ∀ i : (MaxContactCoverData.chosenCoverData T hvImpl).idx,
      imageIdealSheaf ((MaxContactCoverData.chosenCoverData T hvImpl).ι i)
          ((MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i) =
        idealSheafData_7 (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i)
          ((MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i) :=
    fun _ => (imageIdealSheafIdentity _ _).symm
  show (MaxContactCoverData.chosenCoverData T hvImpl).iInfImageIdeal = _
  unfold MaxContactReduction.FiniteOpenCoverWithIdeals.iInfImageIdeal
  exact iInf_congr h

theorem maxContactCoverDataLeMaxContact (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    MaxContactCoverData.coverMaxContactIdeal T hvImpl ≤
      idealSheafData_7 (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) ((MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i) := by
  refine le_trans (le_of_eq (maxContactCoverDataIdentity_4 T hvImpl)) ?_
  exact iInf_le (fun j : (MaxContactCoverData.chosenCoverData T hvImpl).idx =>
    idealSheafData_7 (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl j) ((MaxContactCoverData.chosenCoverData T hvImpl).localIdeal j)) i

theorem maxContactCoverDataBound (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    (MaxContactCoverData.coverMaxContactIdeal T hvImpl).comap (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) ≤
      (MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i :=
  le_trans (Scheme.IdealSheafData.comap_mono _
      ((maxContactCoverDataLeMaxContact T hvImpl i).trans_eq (imageIdealSheafIdentity _ _)))
    (Scheme.IdealSheafData.comap_map_le _ _)

private theorem rangeInclusion_13 {X : Scheme.{u}} (U : X.Opens) :
    Set.range U.ι.base ⊆ (U : Set ↥X) :=
  (Scheme.Opens.range_ι U).subset

private theorem comap_comap_eq_of_comp_eq {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Z) (a' : W ⟶ Y)
    (b' : Y ⟶ Z) (hsq : a ≫ b = a' ≫ b') (I : Z.IdealSheafData) :
    (I.comap b).comap a = (I.comap b').comap a' := by
  have h1 : (I.comap b).comap a = I.comap (a ≫ b) := by
    simp [Scheme.IdealSheafData.comap_comp]
  have h2 : (I.comap b').comap a' = I.comap (a' ≫ b') := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [h1, h2, hsq]

private theorem restrictIdeal_coverTripleOpen_coverMaxContactIdeal (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (hres : ∀ i : (MaxContactCoverData.chosenCoverData T hvImpl).idx,
      (MaxContactCoverData.coverMaxContactIdeal T hvImpl).comap (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) =
        (MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    @restrictIdeal (MaxContactCoverData.coverTriple T hvImpl).scheme
        (MaxContactCoverData.coverMaxContactIdeal T hvImpl) (MaxContactOpenCover.coverTripleOpen T hvImpl i) =
      ((MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i).comap (MaxContactOpenCover.coverPieceIso T hvImpl i).inv :=
  (MaxContactOpenCover.restrictIdeal_coverTripleOpen T hvImpl i (MaxContactCoverData.coverMaxContactIdeal T hvImpl)).trans
    (congrArg (fun J : (MaxContactOpenCover.coverPiece T hvImpl i).IdealSheafData =>
      J.comap (MaxContactOpenCover.coverPieceIso T hvImpl i).inv) (hres i))

theorem isMaxContactHypersurface_coverMaxContactIdeal (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    [AlgebraicGeometry.LocallyOfFiniteType (MaxContactCoverData.coverTriple T hvImpl).objSpec]
    (hgood : MaxContactReduction.IsMaxContactCover T (MaxContactCoverData.chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T))
    (hres : ∀ i : (MaxContactCoverData.chosenCoverData T hvImpl).idx,
      (MaxContactCoverData.coverMaxContactIdeal T hvImpl).comap (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) =
        (MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i) :
    IsMaxContactHypersurface (MaxContactCoverData.coverTriple T hvImpl).base
      (MaxContactCoverData.coverTriple T hvImpl).objSpec (MaxContactCoverData.coverTriple T hvImpl).ideal
      (MaxContactCoverData.tunedMult T) (MaxContactCoverData.coverMaxContactIdeal T hvImpl) := by
  have := hvImpl.charZero
  have := hvImpl.smooth
  have := hvImpl.locallyOfFiniteType
  have hftc : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactCoverData.coverMapImpl T hvImpl ≫ T.objSpec) :=
    (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactCoverData.coverTriple T hvImpl).objSpec)
  intro x
  obtain ⟨i, hxi⟩ := MaxContactOpenCover.exists_mem_coverTripleOpen T hvImpl x
  have hAff0 : AlgebraicGeometry.IsAffine (MaxContactOpenCover.coverPiece T hvImpl i) := hgood.isAffine i
  have haffineOpen : IsAffineOpen (MaxContactOpenCover.coverTripleOpen T hvImpl i) :=
    isAffineOpen_opensRange (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i)
  refine ⟨MaxContactOpenCover.coverTripleOpen T hvImpl i, haffineOpen, hxi, ?_⟩
  have hMaxContactOpenCoverIdentity : MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i ≫ MaxContactCoverData.coverMapImpl T hvImpl =
      ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i).ι :=
    sigmaIdentity T.scheme (MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i
  have hsub : ∀ y : ↥(MaxContactCoverData.coverTriple T hvImpl).scheme,
      y ∈ (↑(MaxContactOpenCover.coverTripleOpen T hvImpl i) :
        Set ↥(MaxContactCoverData.coverTriple T hvImpl).scheme) →
      (MaxContactCoverData.coverMapImpl T hvImpl).base y ∈
        (↑((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i) : Set ↥T.scheme) := by
    intro y hy
    have hy' : y ∈ Set.range (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i).base := hy
    obtain ⟨z, rfl⟩ := hy'
    have hz : (MaxContactCoverData.coverMapImpl T hvImpl).base ((MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i).base z) =
        ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i).ι.base z := by
      rw [← hMaxContactOpenCoverIdentity]
      rfl
    rw [hz]
    exact rangeInclusion_13 _ ⟨z, rfl⟩
  rcases hgood.dichotomy i with ⟨hdisj, htop⟩ | ⟨n, c, j, hloc, hmcImpl⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro y hy hy2
      have hy3Impl : y ∈ orderAtLeastLocus
          ((MaxContactCoverData.schemeIdealSheafData T hvImpl).comap (MaxContactCoverData.coverMapImpl T hvImpl))
          (MaxContactCoverData.tunedMult T) := hy
      rw [orderAtLeastLocusEqBase T.base T.objSpec (MaxContactCoverData.coverMapImpl T hvImpl)
        (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T)] at hy3Impl
      have hy4Impl : (MaxContactCoverData.coverMapImpl T hvImpl).base y ∈
          orderAtLeastLocus (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T) := hy3Impl
      exact (Set.disjoint_left.mp hdisj) hy4Impl (hsub y hy2)
    · rw [restrictIdeal_coverTripleOpen_coverMaxContactIdeal T hvImpl hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
  · right
    refine ⟨n, MaxContactOpenCover.coverEtaleChart T hvImpl i c, j, ?_, ?_⟩
    · rw [restrictIdeal_coverTripleOpen_coverMaxContactIdeal T hvImpl hres i, hloc]
      exact (MaxContactOpenCover.coverEtaleChart_coordIdeal T hvImpl i c {j}).symm
    · have hmc' : c.coordIdeal {j} ≤
          (maxContactIdeal T.base T.objSpec (MaxContactCoverData.schemeIdealSheafData T hvImpl)
            (MaxContactCoverData.tunedMult T)).comap
            ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i).ι := hmcImpl
      have hmax : maxContactIdeal (MaxContactCoverData.coverTriple T hvImpl).base
            (MaxContactCoverData.coverTriple T hvImpl).objSpec
            (MaxContactCoverData.coverTriple T hvImpl).ideal (MaxContactCoverData.tunedMult T) =
          (maxContactIdeal T.base T.objSpec (MaxContactCoverData.schemeIdealSheafData T hvImpl)
            (MaxContactCoverData.tunedMult T)).comap (MaxContactCoverData.coverMapImpl T hvImpl) :=
        derivIdealSheafIterate_comap T.base T.objSpec (MaxContactCoverData.coverMapImpl T hvImpl)
          (MaxContactCoverData.tunedMult T - 1) (MaxContactCoverData.schemeIdealSheafData T hvImpl)
      have h1 : (MaxContactOpenCover.coverEtaleChart T hvImpl i c).coordIdeal {j}
          = (c.coordIdeal {j}).comap (MaxContactOpenCover.coverPieceIso T hvImpl i).inv :=
        MaxContactOpenCover.coverEtaleChart_coordIdeal T hvImpl i c {j}
      have h2 := comap_comap_eq_of_comp_eq (MaxContactOpenCover.coverTripleOpen T hvImpl i).ι
        (MaxContactCoverData.coverMapImpl T hvImpl)
        (MaxContactOpenCover.coverPieceIso T hvImpl i).inv ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i).ι
        (MaxContactOpenCover.coverTripleOpenEqCoverPieceIso T hvImpl i)
        (maxContactIdeal T.base T.objSpec (MaxContactCoverData.schemeIdealSheafData T hvImpl)
          (MaxContactCoverData.tunedMult T))
      have h3 : (c.coordIdeal {j}).comap (MaxContactOpenCover.coverPieceIso T hvImpl i).inv ≤
          ((maxContactIdeal T.base T.objSpec (MaxContactCoverData.schemeIdealSheafData T hvImpl)
            (MaxContactCoverData.tunedMult T)).comap
              ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i).ι).comap
            (MaxContactOpenCover.coverPieceIso T hvImpl i).inv :=
        Scheme.IdealSheafData.comap_mono _ hmc'
      show (MaxContactOpenCover.coverEtaleChart T hvImpl i c).coordIdeal {j} ≤
        restrictIdeal (maxContactIdeal (MaxContactCoverData.coverTriple T hvImpl).base
          (MaxContactCoverData.coverTriple T hvImpl).objSpec
          (MaxContactCoverData.coverTriple T hvImpl).ideal (MaxContactCoverData.tunedMult T))
          (MaxContactOpenCover.coverTripleOpen T hvImpl i)
      rw [hmax]
      exact (le_of_eq h1).trans (le_of_le_of_eq h3 h2.symm)

theorem inStrictNormalCrossingPositionAt_coverMaxContactIdeal (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (hgood : MaxContactReduction.IsMaxContactCover T (MaxContactCoverData.chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T))
    (hres : ∀ i : (MaxContactCoverData.chosenCoverData T hvImpl).idx,
      (MaxContactCoverData.coverMaxContactIdeal T hvImpl).comap (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) =
        (MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i)
    (x : ↥(MaxContactCoverData.coverTriple T hvImpl).scheme) :
    InStrictNormalCrossingPositionAt (MaxContactCoverData.coverTriple T hvImpl).objSpec
      [MaxContactCoverData.coverMaxContactIdeal T hvImpl] x := by
  obtain ⟨i, hxi⟩ := MaxContactOpenCover.exists_mem_coverTripleOpen T hvImpl x
  have h1 := MaxContactOpenCover.restrictIdeal_coverTripleOpen T hvImpl i (MaxContactCoverData.coverMaxContactIdeal T hvImpl)
  rcases hgood.dichotomy i with ⟨hHgoodDichotomy, htop⟩ | ⟨n, c, j, hlocal, hHgoodDichotomy_2⟩
  · have h2 : ((MaxContactCoverData.coverMaxContactIdeal T hvImpl).comap (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i)).comap
        (MaxContactOpenCover.coverPieceIso T hvImpl i).inv = ⊤ := by
      rw [hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
    have key := h1.trans h2
    have hsmImpl : AlgebraicGeometry.Smooth (MaxContactCoverData.coverTriple T hvImpl).objSpec := by
      have := MaxContactCoverData.smooth_coverMap_of_isAdmissible T hvImpl
      have := hvImpl.smooth
      exact (inferInstance : AlgebraicGeometry.Smooth
        (MaxContactCoverData.coverMapImpl T hvImpl ≫ T.objSpec))
    obtain ⟨U, m, hxU, hUle, -, ⟨ch⟩⟩ :=
      exists_etaleChart_le (MaxContactCoverData.coverTriple T hvImpl).objSpec x
        (MaxContactOpenCover.coverTripleOpen T hvImpl i) hxi
    have keyU : restrictIdeal (MaxContactCoverData.coverMaxContactIdeal T hvImpl) U = ⊤ := by
      apply restrictIdeal_eq_top_of_le <;> assumption
    refine inStrictNormalCrossingPositionAt_of_exists_etaleChart ⟨U, hxU, m, ch, fun _ => none, ?_, ?_, ?_⟩
    · intro r _hr s _hs t hrtImpl _hst
      simp at hrtImpl
    · intro r hr idxInProof_9
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      exact keyU
    · intro r _hr t hrtImpl
      simp at hrtImpl
  · have h2 : ((MaxContactCoverData.coverMaxContactIdeal T hvImpl).comap (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i)).comap
        (MaxContactOpenCover.coverPieceIso T hvImpl i).inv = (MaxContactOpenCover.coverEtaleChart T hvImpl i c).coordIdeal {j} := by
      rw [hres i, hlocal, MaxContactOpenCover.coverEtaleChart_coordIdeal]
    have key := h1.trans h2
    refine inStrictNormalCrossingPositionAt_of_exists_etaleChart
      ⟨MaxContactOpenCover.coverTripleOpen T hvImpl i, hxi, n, MaxContactOpenCover.coverEtaleChart T hvImpl i c, fun _ => some j,
        ?_, ?_, ?_⟩
    · intro r hr s hs t idxInProof_8 _hst
      have hr1 : r < 1 := by simpa using hr
      have hs1 : s < 1 := by simpa using hs
      omega
    · intro r _hr hnone
      simp at hnone
    · intro r hr t hrtImpl
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      obtain rfl : j = t := Option.some.inj hrtImpl
      exact key

theorem inStrictNormalCrossingPosition_coverMaxContactIdeal (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (hgood : MaxContactReduction.IsMaxContactCover T (MaxContactCoverData.chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T))
    (hres : ∀ i : (MaxContactCoverData.chosenCoverData T hvImpl).idx,
      (MaxContactCoverData.coverMaxContactIdeal T hvImpl).comap (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) =
        (MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i)
    (hsmImpl : IsSmoothDivisor (MaxContactCoverData.coverTriple T hvImpl).objSpec
      (MaxContactCoverData.coverMaxContactIdeal T hvImpl)) :
    InStrictNormalCrossingPosition (MaxContactCoverData.coverTriple T hvImpl).objSpec
      [MaxContactCoverData.coverMaxContactIdeal T hvImpl] := by
  refine (inStrictNormalCrossingPosition_iff _ _).mpr
    ⟨?_, fun x => inStrictNormalCrossingPositionAt_coverMaxContactIdeal T hvImpl hgood hres x⟩
  intro D hD
  have hD' : D = MaxContactCoverData.coverMaxContactIdeal T hvImpl := List.mem_singleton.mp hD
  subst hD'
  exact hsmImpl

end FunctorialResolution

end
