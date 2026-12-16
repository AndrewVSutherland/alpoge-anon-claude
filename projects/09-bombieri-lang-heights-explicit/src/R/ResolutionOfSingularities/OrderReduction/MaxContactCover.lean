import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.StrictTransforms.AwayCoordGenEquivMvPolynomial
import R.ResolutionOfSingularities.EtaleCoordinates.EtaleChartExistence
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.DerivativeIdealSheafOrderDecrease
import R.BlowupsOfSchemes.BlowupSequences.DisjointUnionOfOpens
import R.ResolutionOfSingularities.DerivativeIdeals.MaxContactCoordinate
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.FiniteKrullDim
import R.ResolutionOfSingularities.OrderReduction.TunedMarkedBlowupSeq
import R.ResolutionOfSingularities.OrderReduction.CoverMapSurjective
import R.ResolutionOfSingularities.OrderReduction.MaxContactGeometryHypotheses
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.OrderReduction.DerivedAndCoverTriples
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace MaxContactOpenCover

private theorem isOpenImmersion_fst_of_isPullback
    {P' X' Y' Z' : Scheme.{u}} {p₁ : P' ⟶ X'} {p₂ : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (hsq : IsPullback p₁ p₂ f' g') (hg : IsOpenImmersion g') : IsOpenImmersion p₁ :=
  MorphismProperty.of_isPullback hsq.flip hg

theorem isLocalIsomorphism_fst_of_isPullback {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hsq : IsPullback fst snd f g)
    (hg : MaxContactFunctoriality.IsLocalIsomorphism g) :
    MaxContactFunctoriality.IsLocalIsomorphism fst := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (snd.base x)
  refine ⟨_, ?_, isOpenImmersion_fst_of_isPullback
    ((isPullback_morphismRestrict snd U).flip.paste_horiz hsq) hU⟩
  exact hxU

abbrev coverPiece (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) : Scheme.{u} :=
  (((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i : T.scheme.Opens) : Scheme.{u})

abbrev coverPieceMaxContactCoverData (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    coverPiece T hvImpl i ⟶ (MaxContactCoverData.coverTriple T hvImpl).scheme :=
  Sigma.ι (fun j : (MaxContactCoverData.chosenCoverData T hvImpl).idx =>
    (((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl j : T.scheme.Opens) : Scheme.{u})) i

theorem isOpenImmersion_6 (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    IsOpenImmersion (coverPieceMaxContactCoverData T hvImpl i) := by
  have h : IsOpenImmersion (Sigma.ι (fun j : (MaxContactCoverData.chosenCoverData T hvImpl).idx =>
      (((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl j : T.scheme.Opens) : Scheme.{u})) i) :=
    inferInstance
  exact h

instance instIsOpenImmersionInProof (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    IsOpenImmersion (coverPieceMaxContactCoverData T hvImpl i) :=
  isOpenImmersion_6 T hvImpl i

abbrev coverTripleOpen (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    (MaxContactCoverData.coverTriple T hvImpl).scheme.Opens :=
  (coverPieceMaxContactCoverData T hvImpl i).opensRange

abbrev coverTriplePiece (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) : Scheme.{u} :=
  ((coverTripleOpen T hvImpl i : (MaxContactCoverData.coverTriple T hvImpl).scheme.Opens) : Scheme.{u})

theorem rangeIdentity_319 (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    Set.range (coverPieceMaxContactCoverData T hvImpl i).base = Set.range (coverTripleOpen T hvImpl i).ι.base :=
  ((coverTripleOpen T hvImpl i).range_ι).symm

def coverPieceIso (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    coverPiece T hvImpl i ≅ coverTriplePiece T hvImpl i :=
  IsOpenImmersion.isoOfRangeEq (coverPieceMaxContactCoverData T hvImpl i) (coverTripleOpen T hvImpl i).ι (rangeIdentity_319 T hvImpl i)

theorem coverPieceIsoIdentity (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    (coverPieceIso T hvImpl i).hom ≫ (coverTripleOpen T hvImpl i).ι = coverPieceMaxContactCoverData T hvImpl i :=
  IsOpenImmersion.lift_fac (coverTripleOpen T hvImpl i).ι (coverPieceMaxContactCoverData T hvImpl i)
    (le_of_eq (rangeIdentity_319 T hvImpl i))

theorem exists_mem_coverTripleOpen (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (x : ↥(MaxContactCoverData.coverTriple T hvImpl).scheme) :
    ∃ i : (MaxContactCoverData.chosenCoverData T hvImpl).idx, x ∈ coverTripleOpen T hvImpl i := by
  obtain ⟨⟨i, y⟩, hy⟩ := (AlgebraicGeometry.sigmaMk
    (fun j : (MaxContactCoverData.chosenCoverData T hvImpl).idx =>
      (((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl j : T.scheme.Opens) : Scheme.{u}))).surjective x
  refine ⟨i, ?_⟩
  show x ∈ Set.range (Sigma.ι (fun j : (MaxContactCoverData.chosenCoverData T hvImpl).idx =>
    (((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl j : T.scheme.Opens) : Scheme.{u})) i).base
  refine ⟨y, ?_⟩
  rw [← hy]
  simp

private theorem coverPieceIsoEqCoverTripleOpen (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    (coverPieceIso T hvImpl i).inv ≫ coverPieceMaxContactCoverData T hvImpl i = (coverTripleOpen T hvImpl i).ι := by
  apply AlgebraicGeometry.IsOpenImmersion.lift_fac

private theorem maxContactCoverDataIdentity_2 (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    coverPieceMaxContactCoverData T hvImpl i ≫ MaxContactCoverData.coverMapImpl T hvImpl =
      ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i).ι := by
  rw [MaxContactCoverData.coverMap_eq_sigmaOpensDesc]
  exact sigmaIdentity T.scheme (MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i

theorem coverTripleOpenEqCoverPieceIso (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    (coverTripleOpen T hvImpl i).ι ≫ MaxContactCoverData.coverMapImpl T hvImpl =
      (coverPieceIso T hvImpl i).inv ≫ ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i).ι := by
  have h := coverPieceIsoEqCoverTripleOpen T hvImpl i
  calc (coverTripleOpen T hvImpl i).ι ≫ MaxContactCoverData.coverMapImpl T hvImpl
      = ((coverPieceIso T hvImpl i).inv ≫ coverPieceMaxContactCoverData T hvImpl i) ≫ MaxContactCoverData.coverMapImpl T hvImpl := by rw [h]
    _ = (coverPieceIso T hvImpl i).inv ≫ (coverPieceMaxContactCoverData T hvImpl i ≫ MaxContactCoverData.coverMapImpl T hvImpl) :=
        Category.assoc _ _ _
    _ = (coverPieceIso T hvImpl i).inv ≫ ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i).ι := by
        rw [maxContactCoverDataIdentity_2 T hvImpl i]

theorem restrictIdeal_coverTripleOpen (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx)
    (J : (MaxContactCoverData.coverTriple T hvImpl).scheme.IdealSheafData) :
    restrictIdeal J (coverTripleOpen T hvImpl i) = (J.comap (coverPieceMaxContactCoverData T hvImpl i)).comap (coverPieceIso T hvImpl i).inv := by
  simp only [restrictIdealEqComap, ← coverPieceIsoEqCoverTripleOpen T hvImpl i,
    Scheme.IdealSheafData.comap_comp]

theorem isLocalIsomorphism_coverMap (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    MaxContactFunctoriality.IsLocalIsomorphism (MaxContactCoverData.coverMapImpl T hvImpl) := by
  intro x
  obtain ⟨i, hxi⟩ := exists_mem_coverTripleOpen T hvImpl x
  have hψ : IsOpenImmersion ((coverTripleOpen T hvImpl i).ι ≫ MaxContactCoverData.coverMapImpl T hvImpl) := by
    rw [coverTripleOpenEqCoverPieceIso T hvImpl i]
    infer_instance
  refine ⟨coverTripleOpen T hvImpl i, hxi, ?_⟩
  exact hψ

private theorem coverPieceIso_inv_comp_map_comp_affineSpaceFinToSpec (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) {n : ℕ}
    (c : EtaleChart T.objSpec ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i) n) :
    ((coverPieceIso T hvImpl i).inv ≫ c.map) ≫ affineSpaceFinToSpec T.base n =
      (coverTripleOpen T hvImpl i).ι ≫ (MaxContactCoverData.coverMapImpl T hvImpl ≫ T.objSpec) := by
  have h1 : c.map ≫ affineSpaceFinToSpec T.base n =
      ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i).ι ≫ T.objSpec := c.comp_struct
  have h2 := coverTripleOpenEqCoverPieceIso T hvImpl i
  calc ((coverPieceIso T hvImpl i).inv ≫ c.map) ≫ affineSpaceFinToSpec T.base n
      = (coverPieceIso T hvImpl i).inv ≫ (c.map ≫ affineSpaceFinToSpec T.base n) := Category.assoc _ _ _
    _ = (coverPieceIso T hvImpl i).inv ≫ (((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i).ι ≫ T.objSpec) := by
        rw [h1]
    _ = ((coverPieceIso T hvImpl i).inv ≫ ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i).ι) ≫ T.objSpec :=
        (Category.assoc _ _ _).symm
    _ = ((coverTripleOpen T hvImpl i).ι ≫ MaxContactCoverData.coverMapImpl T hvImpl) ≫ T.objSpec := by rw [h2]
    _ = (coverTripleOpen T hvImpl i).ι ≫ (MaxContactCoverData.coverMapImpl T hvImpl ≫ T.objSpec) :=
        Category.assoc _ _ _

private theorem etale_coverPieceIso_inv_comp_map (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) {n : ℕ}
    (c : EtaleChart T.objSpec ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i) n) :
    AlgebraicGeometry.Etale ((coverPieceIso T hvImpl i).inv ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.isEtale
  have : IsIso (coverPieceIso T hvImpl i).inv := inferInstance
  have : IsOpenImmersion (coverPieceIso T hvImpl i).inv := inferInstance
  have : AlgebraicGeometry.Etale (coverPieceIso T hvImpl i).inv := inferInstance
  infer_instance

def coverEtaleChart (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) {n : ℕ}
    (c : EtaleChart T.objSpec ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i) n) :
    EtaleChart (MaxContactCoverData.coverMapImpl T hvImpl ≫ T.objSpec) (coverTripleOpen T hvImpl i) n where
  map := (coverPieceIso T hvImpl i).inv ≫ c.map
  comp_struct := coverPieceIso_inv_comp_map_comp_affineSpaceFinToSpec T hvImpl i c
  isEtale := etale_coverPieceIso_inv_comp_map T hvImpl i c

theorem coverEtaleChart_coordIdeal (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) {n : ℕ}
    (c : EtaleChart T.objSpec ((MaxContactCoverData.chosenCoverData T hvImpl).opensImpl i) n)
    (S : Finset (Fin n)) :
    (coverEtaleChart T hvImpl i c).coordIdeal S = (c.coordIdeal S).comap (coverPieceIso T hvImpl i).inv := by
  have key : (coordSubspaceIdeal T.base n S).comap ((coverPieceIso T hvImpl i).inv ≫ c.map)
      = ((coordSubspaceIdeal T.base n S).comap c.map).comap (coverPieceIso T hvImpl i).inv := by
    rw [Scheme.IdealSheafData.comap_comp]
  have h1 : (coverEtaleChart T hvImpl i c).coordIdeal S
      = (coordSubspaceIdeal T.base n S).comap ((coverPieceIso T hvImpl i).inv ≫ c.map) :=
    EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal (coverEtaleChart T hvImpl i c) S
  have h2 : (c.coordIdeal S).comap (coverPieceIso T hvImpl i).inv
      = ((coordSubspaceIdeal T.base n S).comap c.map).comap (coverPieceIso T hvImpl i).inv :=
    congrArg (fun J => J.comap (coverPieceIso T hvImpl i).inv) (EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal c S)
  exact h1.trans (key.trans h2.symm)

private theorem compactSpace_of_quasiCompact_toSpec {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (hf : AlgebraicGeometry.QuasiCompact f) : CompactSpace ↥X := by
  have := hf
  exact QuasiCompact.compactSpace_of_compactSpace f

private theorem exists_affineOpen_maxContactCoord_or_disjoint_locus (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    [AlgebraicGeometry.LocallyOfFiniteType T.objSpec]
    (h : ∀ x : ↥T.scheme,
      orderAt (MaxContactCoverData.schemeIdealSheafData T hvImpl) x ≤ ((MaxContactCoverData.tunedMult T : ℕ) : ℕ∞))
    (x : ↥T.scheme) :
    ∃ (V : T.scheme.Opens) (J : (V : Scheme.{u}).IdealSheafData),
      x ∈ V ∧ AlgebraicGeometry.IsAffineOpen V ∧
        ((Disjoint (orderAtLeastLocus (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T))
              (V : Set ↥T.scheme) ∧ J = ⊤) ∨
          ∃ (n : ℕ) (c : EtaleChart T.objSpec V n) (j : Fin n),
            J = c.coordIdeal {j} ∧
              MaxContactReduction.IsMaxContactCoord T.base T.objSpec
                (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T) c j) := by
  classical
  have := hvImpl.charZero
  have := hvImpl.smooth
  have hm : 1 ≤ MaxContactCoverData.tunedMult T := one_le_tuningExponent T.mult
  by_cases hx : x ∈ orderAtLeastLocus (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T)
  · have hordImpl : orderAt (MaxContactCoverData.schemeIdealSheafData T hvImpl) x
        = ((MaxContactCoverData.tunedMult T : ℕ) : ℕ∞) :=
      le_antisymm (h x) ((mem_orderAtLeastLocus_iff _ _ _).1 hx)
    obtain ⟨V, hVaff, hxV, n, c, j, hmcImpl, -⟩ :=
      exists_isMaxContactCoord T.base T.objSpec (MaxContactCoverData.schemeIdealSheafData T hvImpl) hm x hordImpl
    exact ⟨V, c.coordIdeal {j}, hxV, hVaff, Or.inr ⟨n, c, j, rfl, hmcImpl⟩⟩
  · have hclImpl : IsClosed
        (orderAtLeastLocus (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T)) :=
      isClosed_orderAtLeastLocus T.base T.objSpec _ _
    obtain ⟨V, n, hxV, hVW, hVaff, -⟩ :=
      exists_etaleChart_le T.objSpec x
        ⟨(orderAtLeastLocus (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T))ᶜ,
          hclImpl.isOpen_compl⟩ hx
    refine ⟨V, ⊤, hxV, hVaff, Or.inl ⟨?_, rfl⟩⟩
    refine Set.disjoint_left.2 ?_
    intro y hyS hyV
    exact (hVW hyV) hyS

theorem exists_isMaxContactCover (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (h : ∀ x : ↥T.scheme,
      orderAt (MaxContactCoverData.schemeIdealSheafData T hvImpl) x ≤ ((MaxContactCoverData.tunedMult T : ℕ) : ℕ∞)) :
    ∃ D : MaxContactReduction.FiniteOpenCoverWithIdeals T,
      MaxContactReduction.IsMaxContactCover T D hvImpl.locallyOfFiniteType (MaxContactCoverData.schemeIdealSheafData T hvImpl)
        (MaxContactCoverData.tunedMult T) := by
  classical
  have := hvImpl.locallyOfFiniteType
  have : CompactSpace ↥T.scheme := compactSpace_of_quasiCompact_toSpec T.objSpec hvImpl.quasiCompactImpl
  choose V J hxV hVaff hdich using exists_affineOpen_maxContactCoord_or_disjoint_locus T hvImpl h
  have hcover : (Set.univ : Set ↥T.scheme) ⊆
      ⋃ x : ↥T.scheme, ((V x : T.scheme.Opens) : Set ↥T.scheme) := by
    intro y _
    exact Set.mem_iUnion.2 ⟨y, hxV y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : ↥T.scheme => ((V x : T.scheme.Opens) : Set ↥T.scheme))
    (fun x => (V x).isOpen) hcover
  refine ⟨{ idx := {y : ↥T.scheme // y ∈ t},
            finiteIdx := inferInstance,
            opensImpl := fun i => V i.1,
            localIdeal := fun i => J i.1 }, ?_, ?_, ?_⟩
  · refine le_antisymm le_top ?_
    intro y _
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hyi⟩
  · exact fun i => hVaff i.1
  · exact fun i => hdich i.1

def tunedTriple_2 (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) : MarkedIdealWithBoundary.{u} where
  base := T.base
  scheme := T.scheme
  objSpec := T.objSpec
  ideal := MaxContactCoverData.schemeIdealSheafData T hvImpl
  mult := MaxContactCoverData.tunedMult T
  boundary := T.boundary

@[simp] theorem tunedTriple_baseField (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (tunedTriple_2 T hvImpl).base = T.base := rfl

@[simp] theorem tunedTriple_scheme (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (tunedTriple_2 T hvImpl).scheme = T.scheme := rfl

@[simp] theorem tunedTriple_structureMorphism (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (tunedTriple_2 T hvImpl).objSpec = T.objSpec := rfl

@[simp] theorem tunedTriple_ideal (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (tunedTriple_2 T hvImpl).ideal = MaxContactCoverData.schemeIdealSheafData T hvImpl := rfl

@[simp] theorem tunedTriple_mult (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (tunedTriple_2 T hvImpl).mult = MaxContactCoverData.tunedMult T := rfl

@[simp] theorem tunedTriple_boundary (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    (tunedTriple_2 T hvImpl).boundary = T.boundary := rfl

theorem isAdmissible_tunedTriple (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (hnz : NonzeroOnComponents (MaxContactCoverData.schemeIdealSheafData T hvImpl)) :
    (tunedTriple_2 T hvImpl).IsAdmissibleImpl :=
  { charZero := hvImpl.charZero
    locallyOfFiniteType := hvImpl.locallyOfFiniteType
    nonzeroOnComponents := hnz
    one_le_mult := one_le_tuningExponent T.mult
    quasiCompactImpl := hvImpl.quasiCompactImpl
    smooth := hvImpl.smooth
    sncImpl := hvImpl.sncImpl }

theorem coverTriple_eq_tunedTriple_pullbackAlong (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    MaxContactCoverData.coverTriple T hvImpl =
      (tunedTriple_2 T hvImpl).pullbackAlong (MaxContactCoverData.chosenCoverData T hvImpl).disjointUnionImpl
        (MaxContactCoverData.coverMapImpl T hvImpl ≫ T.objSpec) (MaxContactCoverData.coverMapImpl T hvImpl) :=
  rfl

theorem isAffine_coverTriple_scheme (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (hgood : MaxContactReduction.IsMaxContactCover T (MaxContactCoverData.chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T)) :
    AlgebraicGeometry.IsAffine (MaxContactCoverData.coverTriple T hvImpl).scheme :=
  isAffine_sigmaOpens T.scheme (MaxContactCoverData.chosenCoverData T hvImpl).opensImpl hgood.isAffine

theorem quasiCompact_coverMap_comp_structureMorphism (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (hgood : MaxContactReduction.IsMaxContactCover T (MaxContactCoverData.chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T)) :
    AlgebraicGeometry.QuasiCompact (MaxContactCoverData.coverMapImpl T hvImpl ≫ T.objSpec) := by
  have : AlgebraicGeometry.IsAffine ((MaxContactCoverData.chosenCoverData T hvImpl).disjointUnionImpl) :=
    isAffine_coverTriple_scheme T hvImpl hgood
  have : AlgebraicGeometry.IsAffine (MaxContactCoverData.coverTriple T hvImpl).scheme :=
    isAffine_coverTriple_scheme T hvImpl hgood
  have : Subsingleton ↥(AlgebraicGeometry.Spec (CommRingCat.of T.base)) := inferInstance
  constructor
  intro U isClosedInProof_27 schemeInProof_35
  by_cases hUe : U = ∅
  · subst hUe
    rw [Set.preimage_empty]
    exact isCompact_empty
  · have hUuImpl : U = Set.univ := by
      obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hUe
      refine Set.eq_univ_of_forall fun z => ?_
      rwa [Subsingleton.elim z u]
    subst hUuImpl
    rw [Set.preimage_univ]
    exact isCompact_univ

theorem isAdmissible_coverTriple (ci : OrderReduction.OrderReductionHypotheses_2.{u}) (T : MarkedIdealWithBoundary.{u})
    (hvImpl : T.IsAdmissibleImpl)
    (hgood : MaxContactReduction.IsMaxContactCover T (MaxContactCoverData.chosenCoverData T hvImpl) hvImpl.locallyOfFiniteType
      (MaxContactCoverData.schemeIdealSheafData T hvImpl) (MaxContactCoverData.tunedMult T))
    (hnz : NonzeroOnComponents (MaxContactCoverData.schemeIdealSheafData T hvImpl)) :
    (MaxContactCoverData.coverTriple T hvImpl).IsAdmissibleImpl := by
  have hsmImpl : AlgebraicGeometry.Smooth (MaxContactCoverData.coverMapImpl T hvImpl) :=
    MaxContactCoverData.smooth_coverMap_of_isAdmissible T hvImpl
  have hqc : AlgebraicGeometry.QuasiCompact (MaxContactCoverData.coverMapImpl T hvImpl ≫ T.objSpec) :=
    quasiCompact_coverMap_comp_structureMorphism T hvImpl hgood
  have key :=
    @OrderReduction.OrderReductionHypotheses_2.valid_pullbackAlong ci (tunedTriple_2 T hvImpl)
      (isAdmissible_tunedTriple T hvImpl hnz) (MaxContactCoverData.chosenCoverData T hvImpl).disjointUnionImpl
      (MaxContactCoverData.coverMapImpl T hvImpl ≫ T.objSpec) (MaxContactCoverData.coverMapImpl T hvImpl) hsmImpl hqc rfl
  exact key

private theorem isEmpty_irreducibleCloseds_of_isEmpty {C : Type u} [TopologicalSpace C] (h : IsEmpty C) :
    IsEmpty (TopologicalSpace.IrreducibleCloseds C) :=
  ⟨fun Z => h.elim Z.2.1.choose⟩

private theorem topologicalKrullDim_le_of_isEmpty {C B : Type u} [TopologicalSpace C]
    [TopologicalSpace B] (h : IsEmpty C) :
    topologicalKrullDim C ≤ topologicalKrullDim B := by
  have := isEmpty_irreducibleCloseds_of_isEmpty h
  show Order.krullDim (TopologicalSpace.IrreducibleCloseds C)
      ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds B)
  exact Order.krullDim_le_of_strictMono
    (fun Z : TopologicalSpace.IrreducibleCloseds C => isEmptyElim Z)
    (fun a _ _ => isEmptyElim a)

private theorem topologicalKrullDim_ne_bot {B : Type u} [TopologicalSpace B] (b : B) :
    topologicalKrullDim B ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (TopologicalSpace.IrreducibleCloseds B) = ⊥ := hb
  have hE : IsEmpty (TopologicalSpace.IrreducibleCloseds B) := Order.krullDim_eq_bot_iff.mp hb'
  exact hE.elim ⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩

private theorem topologicalKrullDim_le_of_isOpenImmersion {P Q : Scheme.{u}} (f : P ⟶ Q)
    (h : IsOpenImmersion f) : topologicalKrullDim ↥P ≤ topologicalKrullDim ↥Q := by
  have := h
  exact f.isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem topologicalKrullDim_coverTripleOpen_le (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl)
    (i : (MaxContactCoverData.chosenCoverData T hvImpl).idx) :
    topologicalKrullDim
        ↥(↑(coverTripleOpen T hvImpl i) : Set ↥(MaxContactCoverData.coverTriple T hvImpl).scheme)
      ≤ topologicalKrullDim ↥T.scheme := by
  have hψ : IsOpenImmersion ((coverTripleOpen T hvImpl i).ι ≫ MaxContactCoverData.coverMapImpl T hvImpl) := by
    rw [coverTripleOpenEqCoverPieceIso T hvImpl i]
    infer_instance
  exact topologicalKrullDim_le_of_isOpenImmersion
    ((coverTripleOpen T hvImpl i).ι ≫ MaxContactCoverData.coverMapImpl T hvImpl) hψ

theorem krullDimSuccLeDim (T : MarkedIdealWithBoundary.{u}) (hvImpl : T.IsAdmissibleImpl) :
    krullDimSucc (MaxContactCoverData.coverTriple T hvImpl).scheme ≤ T.dim := by
  have hd : topologicalKrullDim ↥T.scheme < ⊤ := hvImpl.topologicalKrullDim_lt_top
  by_cases hTe : IsEmpty ↥T.scheme
  · have hce : IsEmpty ↥(MaxContactCoverData.coverTriple T hvImpl).scheme :=
      ⟨fun x => hTe.elim ((MaxContactCoverData.coverMapImpl T hvImpl).base x)⟩
    exact krullDimSucc_le_krullDimSucc_of_topologicalKrullDim_le _ _
      (topologicalKrullDim_le_of_isEmpty hce) hd
  · obtain ⟨y⟩ : Nonempty ↥T.scheme := not_isEmpty_iff.mp hTe
    have hbot : topologicalKrullDim ↥T.scheme ≠ ⊥ := topologicalKrullDim_ne_bot y
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
    have hmtop : m ≠ ⊤ := by
      rintro rfl
      rw [WithBot.coe_top] at hm
      rw [← hm] at hd
      exact lt_irrefl _ hd
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hmtop
    have hdeq : topologicalKrullDim ↥T.scheme = ((k : ℕ) : WithBot ℕ∞) := by
      rw [← hm, ← hk]
      norm_cast
    refine krullDimSucc_le_krullDimSucc_of_topologicalKrullDim_le _ _ ?_ hd
    rw [hdeq]
    refine topologicalKrullDim_le_natCast_of_isOpenCover
      (fun i : (MaxContactCoverData.chosenCoverData T hvImpl).idx =>
        (↑(coverTripleOpen T hvImpl i) : Set ↥(MaxContactCoverData.coverTriple T hvImpl).scheme))
      (fun i => (coverTripleOpen T hvImpl i).isOpen) ?_ k ?_
    · refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := exists_mem_coverTripleOpen T hvImpl x
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro i
      have hpiece := topologicalKrullDim_coverTripleOpen_le T hvImpl i
      rw [hdeq] at hpiece
      exact hpiece

end MaxContactOpenCover

end FunctorialResolution

end
