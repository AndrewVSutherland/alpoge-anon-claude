import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothOfIsEmpty
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.EmbeddedResolution.SchemeCoproduct
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.OrderReduction.IsMaxContactHypersurface
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.CoverMaxContactIdeal
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.OrderReduction.MaxContactCover
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution.MaxContactCoverGeometry

private theorem map_iInf_of_bijective {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Bijective φ) {ι : Type*} (K : ι → Ideal A) :
    Ideal.map φ (⨅ i, K i) = ⨅ i, Ideal.map φ (K i) :=
  (Ideal.relIsoOfBijective φ hφ).symm.map_iInf K

private theorem bijective_appLE_image {A B : Scheme.{u}} (g : A ⟶ B) [IsOpenImmersion g]
    (S : A.Opens) (e : S ≤ g ⁻¹ᵁ (g ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE g (g ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE g (g ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' g S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

private theorem ideal_iInfImpl {X : Scheme.{u}} {ι : Type v} [Finite ι]
    (I : ι → X.IdealSheafData) (U : X.affineOpens) :
    (⨅ i, I i).ideal U = ⨅ i, (I i).ideal U := by
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_iInf, iInf_apply]

theorem comap_iInfImpl {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {ι : Type v} [Finite ι] (J : ι → Y.IdealSheafData) :
    (⨅ i, J i).comap f = ⨅ i, (J i).comap f := by
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have hU : IsAffineOpen (f ''ᵁ (V : X.Opens)) := V.2.image_of_isOpenImmersion f
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens)) :=
    (f.preimage_image_eq (V : X.Opens)).ge
  have hbij : Function.Bijective
      (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom :=
    bijective_appLE_image f (V : X.Opens) e
  have key : ∀ I : Y.IdealSheafData, (I.comap f).ideal V =
      (I.ideal ⟨f ''ᵁ (V : X.Opens), hU⟩).map
        (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := fun I =>
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f ⟨f ''ᵁ (V : X.Opens), hU⟩ V e
  have h1 : (⨅ i, J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩
      = ⨅ i, (J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩ :=
    ideal_iInfImpl J ⟨f ''ᵁ (V : X.Opens), hU⟩
  have h2 : (⨅ i, (J i).comap f).ideal V = ⨅ i, ((J i).comap f).ideal V :=
    ideal_iInfImpl (fun i => (J i).comap f) V
  rw [h2, key (⨅ i, J i), h1, map_iInf_of_bijective _ hbij]
  exact iInf_congr fun i => (key (J i)).symm

theorem subschemeEqI_2 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f]
    (I : X.IdealSheafData) :
    ((I.subschemeι ≫ f).ker).comap f = I := by
  exact FunctorialResolution.subschemeEqK I f

theorem subschemeEqTop {X X' Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : X' ⟶ Y) [QuasiCompact g]
    (hdisj : ∀ (x : ↥X) (x' : ↥X'), f.base x ≠ g.base x') (J : X'.IdealSheafData) :
    ((J.subschemeι ≫ g).ker).comap f = ⊤ := by
  refine FunctorialResolution.comap_eq_top_of_notMem_support f ((J.subschemeι ≫ g).ker) ?_
  intro x hx
  have hx' : f.base x ∈ (((J.subschemeι ≫ g).ker).support : Set ↥Y) := hx
  rw [Scheme.Hom.support_ker] at hx'
  have hopen : IsOpen (Set.range ⇑f.base) := f.isOpenEmbedding.isOpen_range
  obtain ⟨y, hy1, hy2⟩ :=
    mem_closure_iff.mp hx' (Set.range ⇑f.base) hopen (Set.mem_range_self x)
  obtain ⟨x₀, hx₀⟩ := hy1
  obtain ⟨w, hw⟩ := hy2
  have hwe : g.base (J.subschemeι.base w) = y := by
    rw [← hw]
    simp
  exact hdisj x₀ (J.subschemeι.base w) (hx₀.trans hwe.symm)

variable (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)

instance instIsClosedImmersionMaxContactOpen (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    IsClosedImmersion (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) :=
  FunctorialResolution.isClosedImmersionSigma
    (fun j : (MaxContactCoverData.chosenCoverData T hvImpl).idx => MaxContactOpenCover.coverPiece T hvImpl j) i

theorem isClosedImmersionMaxContactOpen (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    IsClosedImmersion (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) :=
  instIsClosedImmersionMaxContactOpen T hvImpl i

theorem quasiCompactMaxContactOpenCover (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    QuasiCompact (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) :=
  FunctorialResolution.quasiCompactSigma
    (fun j : (MaxContactCoverData.chosenCoverData T hvImpl).idx => MaxContactOpenCover.coverPiece T hvImpl j) i

instance instQuasiCompactMaxContactOpenCover (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    QuasiCompact (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) :=
  quasiCompactMaxContactOpenCover T hvImpl i

theorem maxContactOpenCoverDistinct {i j : (MaxContactCoverData.chosenCoverData T hvImpl).idx} (hij : i ≠ j)
    (x : ↥(MaxContactOpenCover.coverPiece T hvImpl i)) (y : ↥(MaxContactOpenCover.coverPiece T hvImpl j)) :
    (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i).base x ≠ (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl j).base y := by
  exact FunctorialResolution.sigmaDistinct
    (fun k : (MaxContactCoverData.chosenCoverData T hvImpl).idx => MaxContactOpenCover.coverPiece T hvImpl k) hij x y

theorem maxContactCoverDataIdentity_3 (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    ((((MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i).subschemeι ≫
        MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i).ker).comap (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) =
      (MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i := by
  exact subschemeEqI_2 (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) _

theorem maxContactCoverDataEqTop {i j : (MaxContactCoverData.chosenCoverData T hvImpl).idx} (hij : i ≠ j) :
    ((((MaxContactCoverData.chosenCoverData T hvImpl).localIdeal j).subschemeι ≫
        MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl j).ker).comap (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) = ⊤ := by
  exact subschemeEqTop (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl j)
    (maxContactOpenCoverDistinct T hvImpl hij) _

theorem maxContactCoverDataIdentity (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    (MaxContactCoverData.coverMaxContactIdeal T hvImpl).comap (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) =
      (MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i := by
  have key : (⨅ j : (MaxContactCoverData.chosenCoverData T hvImpl).idx,
      (((MaxContactCoverData.chosenCoverData T hvImpl).localIdeal j).subschemeι ≫
        MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl j).ker).comap (MaxContactOpenCover.coverPieceMaxContactCoverData T hvImpl i) =
      (MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i := by
    rw [comap_iInfImpl]
    refine le_antisymm (le_trans (iInf_le _ i) (le_of_eq (maxContactCoverDataIdentity_3 T hvImpl i)))
      (le_iInf fun j => ?_)
    rcases eq_or_ne j i with rfl | h
    · exact le_of_eq (maxContactCoverDataIdentity_3 T hvImpl _).symm
    · rw [maxContactCoverDataEqTop T hvImpl h.symm]
      exact le_top
  exact key

theorem restrictIdeal_2 (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    restrictIdeal (X := (MaxContactCoverData.coverTriple T hvImpl).scheme)
        (MaxContactCoverData.coverMaxContactIdeal T hvImpl) (MaxContactOpenCover.coverTripleOpen T hvImpl i) =
      ((MaxContactCoverData.chosenCoverData T hvImpl).localIdeal i).comap (MaxContactOpenCover.coverPieceIso T hvImpl i).inv := by
  rw [MaxContactOpenCover.restrictIdeal_coverTripleOpen T hvImpl i (MaxContactCoverData.coverMaxContactIdeal T hvImpl)]
  exact congrArg
    (fun J : (MaxContactOpenCover.coverPiece T hvImpl i).IdealSheafData =>
      J.comap (MaxContactOpenCover.coverPieceIso T hvImpl i).inv)
    (maxContactCoverDataIdentity T hvImpl i)

theorem isMaxContactHypersurface_coverMaxContactIdeal_2
    [AlgebraicGeometry.LocallyOfFiniteType (MaxContactCoverData.coverTriple T hvImpl).objSpec]
    (hgood : MaxContactReduction.IsMaxContactCover T (MaxContactCoverData.chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T)) :
    IsMaxContactHypersurface (MaxContactCoverData.coverTriple T hvImpl).base
      (MaxContactCoverData.coverTriple T hvImpl).objSpec (MaxContactCoverData.coverTriple T hvImpl).ideal
      (MaxContactCoverData.tunedMult T) (MaxContactCoverData.coverMaxContactIdeal T hvImpl) :=
  FunctorialResolution.isMaxContactHypersurface_coverMaxContactIdeal T hvImpl hgood (maxContactCoverDataIdentity T hvImpl)

theorem inStrictNormalCrossingPositionAt_of_isMaxContactCover
    (hgood : MaxContactReduction.IsMaxContactCover T (MaxContactCoverData.chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T))
    (x : ↥(MaxContactCoverData.coverTriple T hvImpl).scheme) :
    InStrictNormalCrossingPositionAt (MaxContactCoverData.coverTriple T hvImpl).objSpec
      [MaxContactCoverData.coverMaxContactIdeal T hvImpl] x :=
  FunctorialResolution.inStrictNormalCrossingPositionAt_coverMaxContactIdeal T hvImpl hgood (maxContactCoverDataIdentity T hvImpl) x

theorem inStrictNormalCrossingPosition_of_isMaxContactCover
    (hgood : MaxContactReduction.IsMaxContactCover T (MaxContactCoverData.chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T))
    (hsmImpl : IsSmoothDivisor (MaxContactCoverData.coverTriple T hvImpl).objSpec
      (MaxContactCoverData.coverMaxContactIdeal T hvImpl)) :
    InStrictNormalCrossingPosition (MaxContactCoverData.coverTriple T hvImpl).objSpec
      [MaxContactCoverData.coverMaxContactIdeal T hvImpl] :=
  FunctorialResolution.inStrictNormalCrossingPosition_coverMaxContactIdeal T hvImpl hgood (maxContactCoverDataIdentity T hvImpl) hsmImpl

end FunctorialResolution.MaxContactCoverGeometry

end
