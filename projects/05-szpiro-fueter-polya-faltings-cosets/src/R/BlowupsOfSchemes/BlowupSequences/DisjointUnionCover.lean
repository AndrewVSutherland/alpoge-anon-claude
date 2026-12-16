import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateDivisorSmoothness
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.BlowupsOfSchemes.BlowupSequences.DisjointUnionOfOpens
import R.ResolutionOfSingularities.EtaleCoordinates.SchemeMorphismProperties
import R.ResolutionOfSingularities.OrderReduction.TunedSheaf
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.OrderReduction.MaxContactReduction
import R.ResolutionOfSingularities.OrderReduction.DescentHypotheses
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace MaxContactReduction

namespace FiniteOpenCoverWithIdeals

variable {T : MarkedIdealWithBoundary.{u}}

abbrev iteratedPreimage (D : FiniteOpenCoverWithIdeals T) (i : D.idx) : Scheme.{u} := (D.opensImpl i).toScheme

abbrev iteratedPreimageDisjointUnion (D : FiniteOpenCoverWithIdeals T) (i : D.idx) : D.iteratedPreimage i ⟶ D.disjointUnionImpl :=
  Sigma.ι (fun j : D.idx => (D.opensImpl j).toScheme) i

theorem isOpenImmersion_7 (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    IsOpenImmersion (D.iteratedPreimageDisjointUnion i) := by
  show IsOpenImmersion (Sigma.ι (fun j : D.idx => (D.opensImpl j).toScheme) i)
  infer_instance

instance instIsOpenImmersionInProof_2 (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    IsOpenImmersion (D.iteratedPreimageDisjointUnion i) :=
  isOpenImmersion_7 D i

theorem isClosedImmersion_5 (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    IsClosedImmersion (D.iteratedPreimageDisjointUnion i) := by
  show IsClosedImmersion (Sigma.ι (fun j : D.idx => (D.opensImpl j).toScheme) i)
  infer_instance

instance instIsClosedImmersion (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    IsClosedImmersion (D.iteratedPreimageDisjointUnion i) :=
  isClosedImmersion_5 D i

theorem quasiCompactInProof_5 (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    QuasiCompact (D.iteratedPreimageDisjointUnion i) := by
  show QuasiCompact (Sigma.ι (fun j : D.idx => (D.opensImpl j).toScheme) i)
  infer_instance

instance instQuasiCompact_2 (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    QuasiCompact (D.iteratedPreimageDisjointUnion i) :=
  quasiCompactInProof_5 D i

theorem disjointUnionMapEqOpens (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    D.iteratedPreimageDisjointUnion i ≫ D.disjointUnionMap = (D.opensImpl i).ι := by
  exact sigmaIdentity T.scheme D.opensImpl i

theorem disjointUnionMapEqOpens_2 (D : FiniteOpenCoverWithIdeals T) (i : D.idx) {Z : Scheme.{u}}
    (h : T.scheme ⟶ Z) :
    D.iteratedPreimageDisjointUnion i ≫ D.disjointUnionMap ≫ h = (D.opensImpl i).ι ≫ h := by
  exact sigmaIdentity_3 T.scheme D.opensImpl i h

theorem disjointUnionMapMemOpens (D : FiniteOpenCoverWithIdeals T) (i : D.idx) (y : D.iteratedPreimage i) :
    D.disjointUnionMap.base ((D.iteratedPreimageDisjointUnion i).base y) ∈ D.opensImpl i := by
  have hmem : D.disjointUnionMap.base ((D.iteratedPreimageDisjointUnion i).base y) ∈ Set.range (D.opensImpl i).ι.base := by
    rw [← disjointUnionMapEqOpens D i]
    exact ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι] at hmem
  exact hmem

private theorem imageIdealSheafEqLocalIdeal (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    (imageIdealSheaf (D.iteratedPreimageDisjointUnion i) (D.localIdeal i)).comap (D.iteratedPreimageDisjointUnion i) = D.localIdeal i :=
  FunctorialResolution.subschemeEqK (D.localIdeal i) (D.iteratedPreimageDisjointUnion i)

private theorem imageIdealSheaf_eq_ker_2 {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (I : X.IdealSheafData) : imageIdealSheaf f I = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

private theorem subsingleton_sections_bot (Z : Scheme.{u}) :
    Subsingleton ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) := by
  have ht : CategoryTheory.Limits.IsTerminal (Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) :=
    TopCat.Sheaf.isTerminalOfEmpty Z.sheaf
  refine ⟨fun a b => ?_⟩
  have h := ht.hom_ext
    (CommRingCat.ofHom (RingHom.fst ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
    (CommRingCat.ofHom (RingHom.snd ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
  exact congrArg (fun m => (CommRingCat.Hom.hom m) (a, b)) h

private theorem ideal_ker_eq_top_of_disjoint {Y Z : Scheme.{u}} (g : Z ⟶ Y) [QuasiCompact g]
    (U : Y.affineOpens) (hdisj : ∀ z : ↥Z, g.base z ∉ (U.1 : Set ↥Y)) :
    (Scheme.Hom.ker g).ideal U = ⊤ := by
  have hempty : g ⁻¹ᵁ U.1 = ⊥ := by
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_bot]
    refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    exact hdisj z hz
  have hsub : Subsingleton ↥(Z.presheaf.obj (Opposite.op (g ⁻¹ᵁ U.1))) := by
    rw [hempty]
    exact subsingleton_sections_bot Z
  rw [Scheme.Hom.ker_apply]
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [RingHom.mem_ker, map_one]
  exact Subsingleton.elim _ _

private theorem ideal_imageIdealSheaf_eq_top_of_ne (D : FiniteOpenCoverWithIdeals T) {i j : D.idx} (hij : j ≠ i)
    (W : D.disjointUnionImpl.Opens) (hW : IsAffineOpen W)
    (hsub : ∀ y ∈ (W : Set ↥D.disjointUnionImpl), y ∈ Set.range (D.iteratedPreimageDisjointUnion i).base) :
    (imageIdealSheaf (D.iteratedPreimageDisjointUnion j) (D.localIdeal j)).ideal ⟨W, hW⟩ = ⊤ := by
  rw [imageIdealSheaf_eq_ker_2]
  refine ideal_ker_eq_top_of_disjoint ((D.localIdeal j).subschemeι ≫ D.iteratedPreimageDisjointUnion j) ⟨W, hW⟩ ?_
  intro z hz
  obtain ⟨v, hvImpl⟩ := hsub _ hz
  have hcomp : ((D.localIdeal j).subschemeι ≫ D.iteratedPreimageDisjointUnion j).base z
      = (D.iteratedPreimageDisjointUnion j).base ((D.localIdeal j).subschemeι.base z) := rfl
  exact sigmaDistinct (fun t : D.idx => (D.opensImpl t).toScheme) hij
    ((D.localIdeal j).subschemeι.base z) v (hcomp.symm.trans hvImpl.symm)

theorem iInfImageIdealEqLocalIdeal (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    D.iInfImageIdeal.comap (D.iteratedPreimageDisjointUnion i) = D.localIdeal i := by
  have hglue : D.iInfImageIdeal
      = ⨅ j : D.idx, imageIdealSheaf (D.iteratedPreimageDisjointUnion j) (D.localIdeal j) := rfl
  refine le_antisymm ?_ ?_
  · rw [hglue]
    exact le_trans (Scheme.IdealSheafData.comap_mono (D.iteratedPreimageDisjointUnion i) (iInf_le _ i))
      (le_of_eq (imageIdealSheafEqLocalIdeal D i))
  · rw [Scheme.IdealSheafData.le_def]
    intro V
    have hW : IsAffineOpen ((D.iteratedPreimageDisjointUnion i) ''ᵁ V.1) :=
      V.2.image_of_isOpenImmersion (D.iteratedPreimageDisjointUnion i)
    have hle : V.1 ≤ (D.iteratedPreimageDisjointUnion i) ⁻¹ᵁ ((D.iteratedPreimageDisjointUnion i) ''ᵁ V.1) := fun x hx => ⟨x, hx, rfl⟩
    have hsub : ∀ y ∈ ((((D.iteratedPreimageDisjointUnion i) ''ᵁ V.1) : D.disjointUnionImpl.Opens) : Set ↥D.disjointUnionImpl),
        y ∈ Set.range (D.iteratedPreimageDisjointUnion i).base := by
      rintro y ⟨v, hvImpl, rfl⟩
      exact ⟨v, rfl⟩
    have h1 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE D.iInfImageIdeal (D.iteratedPreimageDisjointUnion i)
      ⟨_, hW⟩ V hle
    have h2 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE
      (imageIdealSheaf (D.iteratedPreimageDisjointUnion i) (D.localIdeal i)) (D.iteratedPreimageDisjointUnion i) ⟨_, hW⟩ V hle
    have h3 : D.iInfImageIdeal.ideal ⟨_, hW⟩
        = (imageIdealSheaf (D.iteratedPreimageDisjointUnion i) (D.localIdeal i)).ideal ⟨_, hW⟩ := by
      rw [hglue]
      simp only [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
      refine le_antisymm (iInf_le _ i) (le_iInf fun j => ?_)
      by_cases hj : j = i
      · rw [hj]
      · rw [ideal_imageIdealSheaf_eq_top_of_ne D hj _ hW hsub]
        exact le_top
    have h4 : (D.iInfImageIdeal.comap (D.iteratedPreimageDisjointUnion i)).ideal V = (D.localIdeal i).ideal V := by
      rw [h1, h3, ← h2, imageIdealSheafEqLocalIdeal D i]
    exact le_of_eq h4.symm

abbrev summandOpen (D : FiniteOpenCoverWithIdeals T) (i : D.idx) : D.disjointUnionImpl.Opens :=
  (D.iteratedPreimageDisjointUnion i).opensRange

theorem rangeIdentity_214 (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    Set.range (D.iteratedPreimageDisjointUnion i).base = Set.range (D.summandOpen i).ι.base :=
  (Scheme.Opens.range_ι (D.summandOpen i)).symm

abbrev summandIso (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    D.iteratedPreimage i ≅ (D.summandOpen i).toScheme :=
  IsOpenImmersion.isoOfRangeEq (D.iteratedPreimageDisjointUnion i) (D.summandOpen i).ι (rangeIdentity_214 D i)

theorem summandIsoIdentity (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    (D.summandIso i).hom ≫ (D.summandOpen i).ι = D.iteratedPreimageDisjointUnion i := by
  show (IsOpenImmersion.isoOfRangeEq (D.iteratedPreimageDisjointUnion i) (D.summandOpen i).ι
      (rangeIdentity_214 D i)).hom ≫ (D.summandOpen i).ι = D.iteratedPreimageDisjointUnion i
  simp

theorem summandOpenEqSummandIso (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    (D.summandOpen i).ι ≫ D.disjointUnionMap = (D.summandIso i).inv ≫ (D.opensImpl i).ι := by
  have h : (D.summandIso i).inv ≫ D.iteratedPreimageDisjointUnion i = (D.summandOpen i).ι := by
    simp [FiniteOpenCoverWithIdeals.summandIso]
  rw [← h, Category.assoc, disjointUnionMapEqOpens]

theorem baseEqX (D : FiniteOpenCoverWithIdeals T) (x : ↥D.disjointUnionImpl) :
    ∃ (i : D.idx) (y : D.iteratedPreimage i), (D.iteratedPreimageDisjointUnion i).base y = x := by
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk fun j : D.idx => (D.opensImpl j).toScheme).surjective x
  refine ⟨i, y, ?_⟩
  show (Sigma.ι (fun j : D.idx => (D.opensImpl j).toScheme) i).base y = x
  simpa using hx

theorem exists_mem_summandOpen (D : FiniteOpenCoverWithIdeals T) (x : ↥D.disjointUnionImpl) :
    ∃ i : D.idx, x ∈ D.summandOpen i := by
  have hsurj : Function.Surjective ⇑(sigmaMk fun j : D.idx => (D.opensImpl j).toScheme) :=
    (sigmaMk fun j : D.idx => (D.opensImpl j).toScheme).surjective
  obtain ⟨⟨i, y⟩, hx⟩ := hsurj x
  have hx' : (Sigma.ι (fun j : D.idx => (D.opensImpl j).toScheme) i).base y = x := by
    simpa using hx
  refine ⟨i, ?_⟩
  have hmem : x ∈ Set.range (D.iteratedPreimageDisjointUnion i).base := ⟨y, hx'⟩
  exact hmem

theorem isAffineOpen_summandOpen (D : FiniteOpenCoverWithIdeals T) (i : D.idx) (h : IsAffineOpen (D.opensImpl i)) :
    IsAffineOpen (D.summandOpen i) := by
  have hA : IsAffine ((D.opensImpl i).toScheme) := h
  have hO : IsOpenImmersion (D.iteratedPreimageDisjointUnion i) := isOpenImmersion_7 D i
  exact isAffineOpen_opensRange (D.iteratedPreimageDisjointUnion i)

theorem restrictIdeal_summandOpen (D : FiniteOpenCoverWithIdeals T) (i : D.idx) (J : D.disjointUnionImpl.IdealSheafData) :
    restrictIdeal J (D.summandOpen i) = (J.comap (D.iteratedPreimageDisjointUnion i)).comap (D.summandIso i).inv := by
  have h : (D.summandIso i).inv ≫ D.iteratedPreimageDisjointUnion i = (D.summandOpen i).ι := by
    simp [FiniteOpenCoverWithIdeals.summandIso]
  rw [restrictIdealEqComap, ← Scheme.IdealSheafData.comap_comp, h]

theorem restrictIdeal_iInfImageIdeal_summandOpen (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    restrictIdeal D.iInfImageIdeal (D.summandOpen i) =
      (D.localIdeal i).comap (D.summandIso i).inv := by
  rw [restrictIdeal_summandOpen D i D.iInfImageIdeal, iInfImageIdealEqLocalIdeal D i]

theorem iInfImageIdeal_eq_iInf (D : FiniteOpenCoverWithIdeals T) :
    D.iInfImageIdeal = ⨅ i : D.idx, imageIdealSheaf (D.iteratedPreimageDisjointUnion i) (D.localIdeal i) :=
  rfl

theorem iInfImageIdealLeImageIdealSheaf (D : FiniteOpenCoverWithIdeals T) (i : D.idx) :
    D.iInfImageIdeal ≤ imageIdealSheaf (D.iteratedPreimageDisjointUnion i) (D.localIdeal i) := by
  rw [iInfImageIdeal_eq_iInf]
  exact iInf_le _ i

theorem maxContactFunctorialityIsLocal (D : FiniteOpenCoverWithIdeals T) :
    MaxContactFunctoriality.IsLocalIsomorphism D.disjointUnionMap := by
  intro x
  obtain ⟨i, hi⟩ := D.exists_mem_summandOpen x
  refine ⟨D.summandOpen i, hi, ?_⟩
  rw [summandOpenEqSummandIso D i]
  infer_instance

theorem restrictIdeal_comap_disjointUnionMap_summandOpen (D : FiniteOpenCoverWithIdeals T) (i : D.idx)
    (J : T.scheme.IdealSheafData) :
    restrictIdeal (J.comap D.disjointUnionMap) (D.summandOpen i) =
      (restrictIdeal J (D.opensImpl i)).comap (D.summandIso i).inv := by
  rw [restrictIdealEqComap, restrictIdealEqComap, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, summandOpenEqSummandIso]

private theorem summandIso_inv_comp_map_comp_affineSpaceFinToSpec (D : FiniteOpenCoverWithIdeals T) (i : D.idx) {n : ℕ}
    (c : EtaleChart T.objSpec (D.opensImpl i) n) :
    ((D.summandIso i).inv ≫ c.map) ≫ affineSpaceFinToSpec T.base n =
      (D.summandOpen i).ι ≫ (D.disjointUnionMap ≫ T.objSpec) := by
  rw [Category.assoc, c.comp_struct, ← Category.assoc, ← summandOpenEqSummandIso,
    Category.assoc]

private theorem etale_summandIso_inv_comp_map (D : FiniteOpenCoverWithIdeals T) (i : D.idx) {n : ℕ}
    (c : EtaleChart T.objSpec (D.opensImpl i) n) :
    Etale ((D.summandIso i).inv ≫ c.map) := by
  have h1 : Etale c.map := c.isEtale
  have h2 : IsIso ((D.summandIso i).inv) := inferInstance
  have h3 : IsOpenImmersion ((D.summandIso i).inv) := inferInstance
  have h4 : Etale ((D.summandIso i).inv) := inferInstance
  infer_instance

def summandEtaleChart (D : FiniteOpenCoverWithIdeals T) (i : D.idx) {n : ℕ}
    (c : EtaleChart T.objSpec (D.opensImpl i) n) :
    EtaleChart (D.disjointUnionMap ≫ T.objSpec) (D.summandOpen i) n where
  map := (D.summandIso i).inv ≫ c.map
  comp_struct := summandIso_inv_comp_map_comp_affineSpaceFinToSpec D i c
  isEtale := etale_summandIso_inv_comp_map D i c

theorem summandEtaleChart_map (D : FiniteOpenCoverWithIdeals T) (i : D.idx) {n : ℕ}
    (c : EtaleChart T.objSpec (D.opensImpl i) n) :
    (D.summandEtaleChart i c).map = (D.summandIso i).inv ≫ c.map := rfl

theorem summandEtaleChart_coordIdeal (D : FiniteOpenCoverWithIdeals T) (i : D.idx) {n : ℕ}
    (c : EtaleChart T.objSpec (D.opensImpl i) n) (S : Finset (Fin n)) :
    (D.summandEtaleChart i c).coordIdeal S = (c.coordIdeal S).comap (D.summandIso i).inv := by
  rw [EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal, EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal, summandEtaleChart_map,
    ← Scheme.IdealSheafData.comap_comp]

private theorem eq_of_map_eq_of_bijective {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I = Ideal.map φ I') : I = I' := by
  ext x
  constructor
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I' := by
      rw [← h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have haxImpl : a = x := hinj hax
    rw [haxImpl] at ha
    exact ha
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I := by
      rw [h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have haxImpl : a = x := hinj hax
    rw [haxImpl] at ha
    exact ha

private theorem top_le_preimage_opens {X : Scheme.{u}} (V : X.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (TopologicalSpace.Opens.map V.ι.base).obj V := by
  intro y _
  exact y.2

private theorem appLEEqTopIso_3 {X : Scheme.{u}} (V : X.Opens) :
    V.ι.appLE V ⊤ (top_le_preimage_opens V) = V.topIso.inv := by
  simp
  rfl

private theorem idealIdentity_63 {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.Opens) (hV : IsAffineOpen V) (h : I.comap V.ι = J.comap V.ι) :
    I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have key1Impl := Scheme.IdealSheafData.comap_ideal_eq_map_appLE I V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_opens V)
  have key2Impl := Scheme.IdealSheafData.comap_ideal_eq_map_appLE J V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_opens V)
  rw [h] at key1Impl
  have hinj : Function.Injective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_opens V))) := by
    rw [appLEEqTopIso_3 V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_opens V))) := by
    rw [appLEEqTopIso_3 V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact eq_of_map_eq_of_bijective _ hinj hsurj (key1Impl.symm.trans key2Impl)

private theorem iEqJ_29 {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hU : iSup U = ⊤) {I J : X.IdealSheafData}
    (h : ∀ i : ι, I.comap (U i).ι = J.comap (U i).ι) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {W : X.affineOpens // ∃ i : ι, (W.1 : X.Opens) ≤ U i})
    (fun W => W.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ iSup U := by
      rw [hU]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨V, hV, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hi
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, i, hVU⟩, hxV⟩
  · rintro ⟨⟨W, hW⟩, i, hWU⟩
    refine idealIdentity_63 W hW ?_
    have e1 : I.comap W.ι = (I.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    have e2 : J.comap W.ι = (J.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    rw [e1, e2, h i]

theorem jIdentity_12 (D : FiniteOpenCoverWithIdeals T) {J J' : D.disjointUnionImpl.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.iteratedPreimageDisjointUnion i) = J'.comap (D.iteratedPreimageDisjointUnion i)) : J = J' := by
  refine iEqJ_29 (fun i : D.idx => D.summandOpen i) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := D.exists_mem_summandOpen x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i
    have h1 := restrictIdeal_summandOpen D i J
    have h2 := restrictIdeal_summandOpen D i J'
    rw [h i] at h1
    exact h1.trans h2.symm

private theorem ideal_le_of_map_le_of_bijective {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I ≤ Ideal.map φ I') : I ≤ I' := by
  intro a ha
  have h1 : φ a ∈ Ideal.map φ I' := h (Ideal.mem_map_of_mem φ ha)
  obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp h1
  have hbaImpl : b = a := hinj hba
  rwa [hbaImpl] at hb

private theorem idealBound_46 {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : Y.Opens) (hV : IsAffineOpen V) (h : J.comap V.ι ≤ J'.comap V.ι) :
    J.ideal ⟨V, hV⟩ ≤ J'.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have k1Impl := Scheme.IdealSheafData.comap_ideal_eq_map_appLE J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_opens V)
  have k2Impl := Scheme.IdealSheafData.comap_ideal_eq_map_appLE J' V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_opens V)
  have hle := Scheme.IdealSheafData.le_def.mp h ⟨⊤, isAffineOpen_top V.toScheme⟩
  rw [k1Impl, k2Impl, appLEEqTopIso_3 V] at hle
  have hinj : Function.Injective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact ideal_le_of_map_le_of_bijective _ hinj hsurj hle

private theorem le_of_ideal_le_locally {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : ↥Y → Y.Opens) (hmem : ∀ y : ↥Y, y ∈ V y)
    (hloc : ∀ (y : ↥Y) (W : Y.Opens) (hW : IsAffineOpen W), W ≤ V y →
      J.ideal ⟨W, hW⟩ ≤ J'.ideal ⟨W, hW⟩) :
    J ≤ J' := by
  have key : J ⊓ J' = J := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (ι := {W : Y.affineOpens // ∃ y : ↥Y, (W.1 : Y.Opens) ≤ V y})
      (fun W => W.1) ?_ ?_
    · rw [eq_top_iff]
      intro x _
      obtain ⟨W, hW, hxW, hWV⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (hmem x)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, x, hWV⟩, hxW⟩
    · rintro ⟨⟨W, hW⟩, y, hWV⟩
      show (J ⊓ J').ideal ⟨W, hW⟩ = J.ideal ⟨W, hW⟩
      simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, inf_eq_left]
      exact hloc y W hW hWV
  exact inf_eq_left.mp key

theorem jBound_2 (D : FiniteOpenCoverWithIdeals T) {J J' : D.disjointUnionImpl.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.iteratedPreimageDisjointUnion i) ≤ J'.comap (D.iteratedPreimageDisjointUnion i)) : J ≤ J' := by
  classical
  choose idxf hidxf using D.exists_mem_summandOpen
  refine le_of_ideal_le_locally (fun y => D.summandOpen (idxf y)) hidxf ?_
  intro y W hW hWleImpl
  refine idealBound_46 W hW ?_
  have hrange : Set.range W.ι.base ⊆ Set.range (D.iteratedPreimageDisjointUnion (idxf y)).base := by
    rw [Scheme.Opens.range_ι, rangeIdentity_214 D (idxf y), Scheme.Opens.range_ι]
    exact hWleImpl
  have hg : IsOpenImmersion.lift (D.iteratedPreimageDisjointUnion (idxf y)) W.ι hrange ≫ D.iteratedPreimageDisjointUnion (idxf y)
      = W.ι :=
    IsOpenImmersion.lift_fac (D.iteratedPreimageDisjointUnion (idxf y)) W.ι hrange
  have e1 : J.comap W.ι
      = (J.comap (D.iteratedPreimageDisjointUnion (idxf y))).comap
        (IsOpenImmersion.lift (D.iteratedPreimageDisjointUnion (idxf y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  have e2 : J'.comap W.ι
      = (J'.comap (D.iteratedPreimageDisjointUnion (idxf y))).comap
        (IsOpenImmersion.lift (D.iteratedPreimageDisjointUnion (idxf y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  rw [e1, e2]
  exact Scheme.IdealSheafData.comap_mono _ (h (idxf y))

theorem etale_disjointUnionMap (D : FiniteOpenCoverWithIdeals T) : Etale D.disjointUnionMap := by
  exact etale_sigmaOpensDesc T.scheme D.opensImpl

instance instEtaleTotalMap (D : FiniteOpenCoverWithIdeals T) : Etale D.disjointUnionMap :=
  etale_disjointUnionMap D

theorem smooth_disjointUnionMap (D : FiniteOpenCoverWithIdeals T) : Smooth D.disjointUnionMap := by
  have het : Etale D.disjointUnionMap := etale_disjointUnionMap D
  infer_instance

instance instSmoothTotalMap (D : FiniteOpenCoverWithIdeals T) : Smooth D.disjointUnionMap :=
  smooth_disjointUnionMap D

theorem flat_disjointUnionMap (D : FiniteOpenCoverWithIdeals T) : Flat D.disjointUnionMap := by
  have he : Etale D.disjointUnionMap := etale_disjointUnionMap D
  have hs : Smooth D.disjointUnionMap := inferInstance
  infer_instance

theorem locallyOfFiniteType_disjointUnionMap (D : FiniteOpenCoverWithIdeals T) : LocallyOfFiniteType D.disjointUnionMap := by
  exact locallyOfFiniteType_sigmaOpensDesc T.scheme D.opensImpl

instance instLocallyOfFiniteTypeTotalMap (D : FiniteOpenCoverWithIdeals T) : LocallyOfFiniteType D.disjointUnionMap :=
  locallyOfFiniteType_disjointUnionMap D

theorem surjective_disjointUnionMap (D : FiniteOpenCoverWithIdeals T) (h : iSup D.opensImpl = ⊤) :
    Surjective D.disjointUnionMap := by
  exact surjective_sigmaOpensDesc T.scheme D.opensImpl h

theorem isAffine_disjointUnion (D : FiniteOpenCoverWithIdeals T) (h : ∀ i : D.idx, IsAffineOpen (D.opensImpl i)) :
    IsAffine D.disjointUnionImpl := by
  exact isAffine_sigmaOpens T.scheme D.opensImpl h

private theorem subsingleton_spec (k : Type u) [Field k] :
    Subsingleton ↥(Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem quasiCompact_disjointUnionMap_comp (D : FiniteOpenCoverWithIdeals T)
    (h : ∀ i : D.idx, IsAffineOpen (D.opensImpl i)) :
    QuasiCompact (D.disjointUnionMap ≫ T.objSpec) := by
  have haff : IsAffine D.disjointUnionImpl := isAffine_disjointUnion D h
  have hcs : CompactSpace ↥D.disjointUnionImpl := inferInstance
  have hsub : Subsingleton ↥(Spec (CommRingCat.of T.base)) := subsingleton_spec T.base
  exact AlgebraicGeometry.quasiCompact_of_compactSpace_of_subsingleton
    (D.disjointUnionMap ≫ T.objSpec)

theorem isSmoothDivisor_iInfImageIdeal_of_exists_etaleChart (D : FiniteOpenCoverWithIdeals T)
    (h : ∀ i : D.idx, ∃ (n : ℕ) (c : EtaleChart T.objSpec (D.opensImpl i) n),
      D.localIdeal i = ⊤ ∨ ∃ j : Fin n, D.localIdeal i = c.coordIdeal {j}) :
    IsSmoothDivisor (D.disjointUnionMap ≫ T.objSpec) D.iInfImageIdeal := by
  refine FunctorialResolution.isSmoothDivisor_of_locally_coordIdeal D.iInfImageIdeal ?_
  intro x
  obtain ⟨i, hi⟩ := D.exists_mem_summandOpen x
  obtain ⟨n, c, hc⟩ := h i
  refine ⟨D.summandOpen i, hi, n, D.summandEtaleChart i c, ?_⟩
  rcases hc with htop | ⟨j, hj⟩
  · left
    rw [restrictIdeal_iInfImageIdeal_summandOpen D i, htop]
    simp
  · right
    refine ⟨j, ?_⟩
    rw [restrictIdeal_iInfImageIdeal_summandOpen D i, hj]
    exact (summandEtaleChart_coordIdeal D i c {j}).symm

theorem isSmoothDivisorProj (D : FiniteOpenCoverWithIdeals T)
    (halt : ∀ i : D.idx, D.localIdeal i = ⊤ ∨
      ∃ (n : ℕ) (c : EtaleChart T.objSpec (D.opensImpl i) n) (j : Fin n),
        D.localIdeal i = c.coordIdeal {j})
    (hchart : ∀ i : D.idx, ∃ n : ℕ, Nonempty (EtaleChart T.objSpec (D.opensImpl i) n)) :
    IsSmoothDivisor (D.disjointUnionMap ≫ T.objSpec) D.iInfImageIdeal := by
  refine isSmoothDivisor_iInfImageIdeal_of_exists_etaleChart D ?_
  intro i
  rcases halt i with htop | ⟨n, c, j, hj⟩
  · obtain ⟨m, ⟨c⟩⟩ := hchart i
    exact ⟨m, c, Or.inl htop⟩
  · exact ⟨n, c, Or.inr ⟨j, hj⟩⟩

private theorem injectiveBase {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : Function.Injective ⇑f.base := H.base_open.injective

private theorem isOpenMapBase {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpenMap ⇑f.base := H.base_open.isOpenMap

private theorem isOpenRange {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpen (Set.range ⇑f.base) := H.base_open.isOpen_range

private theorem closureInclusion_7 {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A : Set α} (hA : IsClosed A) : closure (f '' A) ∩ Set.range f ⊆ f '' A := by
  rintro x ⟨hxc, y, rfl⟩
  by_contra hx
  have hyA : y ∈ Aᶜ := fun hy => hx ⟨y, hy, rfl⟩
  obtain ⟨w, ⟨a, ha, hfaImpl⟩, ⟨b, hb, hfb⟩⟩ :=
    mem_closure_iff.mp hxc (f '' Aᶜ) (hopen _ hA.isOpen_compl) ⟨y, hyA, rfl⟩
  have hab : a = b := hinj (hfaImpl.trans hfb.symm)
  rw [hab] at ha
  exact ha hb

private theorem closureInclusionHopenSubset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A B : Set α} (hB : IsClosed B) (h : closure (f '' A) ⊆ closure (f '' B)) :
    f '' A ⊆ f '' B := by
  rintro p ⟨a, ha, rfl⟩
  exact closureInclusion_7 hinj hopen hB ⟨h (subset_closure ⟨a, ha, rfl⟩), a, rfl⟩

private theorem zIdentity_81 {Y X P : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace P] {g : Y → X} {φ : P → Y} {ψ : P → X}
    (hcomp : ∀ x, g (φ x) = ψ x) (isClosedRange_5 : IsClosed (Set.range φ))
    (isOpenRange_3 : IsOpen (Set.range φ)) (continuousInProof_102 : Continuous φ)
    (injectiveInProof_269 : Function.Injective ψ) (isOpenMapInProof_2 : IsOpenMap ψ)
    {Z Z' : Set Y} (hZImpl : IsClosed Z) (hZ' : IsClosed Z') (hirr : IsIrreducible Z')
    {z : Y} (hZMembership_5 : z ∈ Z') (hzPImpl : z ∈ Set.range φ)
    (hsub : Z ⊆ Z') (heq : closure (g '' Z) = closure (g '' Z')) : Z = Z' := by
  have hRangeEqBy_35 : Z' ⊆ Set.range φ := by
    by_contra hcon
    obtain ⟨w, hNotSubset, hwP⟩ := Set.not_subset.mp hcon
    obtain ⟨q, -, hq1Impl, hq2Impl⟩ := hirr.isPreirreducible (Set.range φ) (Set.range φ)ᶜ isOpenRange_3
      isClosedRange_5.isOpen_compl ⟨z, hZMembership_5, hzPImpl⟩ ⟨w, hNotSubset, hwP⟩
    exact hq2Impl hq1Impl
  have hZP : Z ⊆ Set.range φ := hsub.trans hRangeEqBy_35
  have hImagePreimageEqOfSubsetIdentity : φ '' (φ ⁻¹' Z) = Z := Set.image_preimage_eq_of_subset hZP
  have hImagePreimageEqOfSubsetIdentity_2 : φ '' (φ ⁻¹' Z') = Z' := Set.image_preimage_eq_of_subset hRangeEqBy_35
  have himgImpl : ∀ S : Set P, g '' (φ '' S) = ψ '' S := by
    intro S
    rw [← Set.image_comp]
    exact Set.image_congr fun a _ => hcomp a
  have h1 : closure (ψ '' (φ ⁻¹' Z)) = closure (ψ '' (φ ⁻¹' Z')) := by
    rw [← himgImpl (φ ⁻¹' Z), ← himgImpl (φ ⁻¹' Z'), hImagePreimageEqOfSubsetIdentity, hImagePreimageEqOfSubsetIdentity_2]
    exact heq
  have hkeyImpl : ψ '' (φ ⁻¹' Z) = ψ '' (φ ⁻¹' Z') :=
    Set.Subset.antisymm
      (closureInclusionHopenSubset injectiveInProof_269 isOpenMapInProof_2 (hZ'.preimage continuousInProof_102) h1.le)
      (closureInclusionHopenSubset injectiveInProof_269 isOpenMapInProof_2 (hZImpl.preimage continuousInProof_102) h1.ge)
  have hABound_3 : φ ⁻¹' Z = φ ⁻¹' Z' := Set.image_injective.mpr injectiveInProof_269 hkeyImpl
  rw [← hImagePreimageEqOfSubsetIdentity, ← hImagePreimageEqOfSubsetIdentity_2, hABound_3]

private theorem withBotSuccToNatBound {a b : WithBot ℕ∞} (hab : a ≤ b) (hb : b < ⊤) :
    withBotSuccToNat a ≤ withBotSuccToNat b := by
  rcases eq_or_ne a ⊥ with ha | ha
  · rw [ha, withBotSuccToNat_bot]
    exact Nat.zero_le _
  · obtain ⟨n, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
    have complexInProof_10 : b ≠ ⊥ := by
      intro hb0Impl
      rw [hb0Impl, le_bot_iff] at hab
      exact ha hab
    obtain ⟨m, rfl⟩ := WithBot.ne_bot_iff_exists.mp complexInProof_10
    have hmn : n ≤ m := WithBot.coe_le_coe.mp hab
    have hmtop : m ≠ ⊤ := by
      intro hm
      rw [hm] at hb
      simp at hb
    rw [withBotSuccToNat_coe, withBotSuccToNat_coe]
    exact Nat.add_le_add_right (ENat.toNat_le_toNat hmn hmtop) 1

theorem krullDimSuccBound (D : FiniteOpenCoverWithIdeals T) (h : topologicalKrullDim ↥T.scheme < ⊤) :
    krullDimSucc D.disjointUnionImpl ≤ krullDimSucc T.scheme := by
  have factorialInProof_2 : topologicalKrullDim ↥D.disjointUnionImpl ≤ topologicalKrullDim ↥T.scheme := by
    show Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥D.disjointUnionImpl) ≤
      Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥T.scheme)
    refine Order.krullDim_le_of_strictMono
      (fun Z => ⟨closure (⇑D.disjointUnionMap.base '' (Z : Set ↥D.disjointUnionImpl)),
        IsIrreducible.closure
          (Z.2.image ⇑D.disjointUnionMap.base
            (TopCat.Hom.hom D.disjointUnionMap.base).continuous.continuousOn),
        isClosed_closure⟩) ?_
    intro Z Z' hlt
    have hsub : (Z : Set ↥D.disjointUnionImpl) ⊆ (Z' : Set ↥D.disjointUnionImpl) := SetLike.coe_subset_coe.mpr hlt.le
    have hDisjointUnionMapInclusion : ⇑D.disjointUnionMap.base '' (Z : Set ↥D.disjointUnionImpl) ⊆
        ⇑D.disjointUnionMap.base '' (Z' : Set ↥D.disjointUnionImpl) := by
      rintro p ⟨a, ha, rfl⟩
      exact ⟨a, hsub ha, rfl⟩
    refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp (closure_mono hDisjointUnionMapInclusion)) (fun hEqImpl => ?_)
    have hclImpl : closure (⇑D.disjointUnionMap.base '' (Z : Set ↥D.disjointUnionImpl))
        = closure (⇑D.disjointUnionMap.base '' (Z' : Set ↥D.disjointUnionImpl)) :=
      congrArg (fun W : TopologicalSpace.IrreducibleCloseds ↥T.scheme =>
        (W : Set ↥T.scheme)) hEqImpl
    have hIsIrreducibleIdentity : IsIrreducible (Z' : Set ↥D.disjointUnionImpl) := Z'.2
    obtain ⟨z, hZMembership_5⟩ := hIsIrreducibleIdentity.nonempty
    obtain ⟨i, y, hy⟩ := D.baseEqX z
    have hclosed : IsClosed (Set.range ⇑(D.iteratedPreimageDisjointUnion i).base) :=
      FunctorialResolution.isClosedRange_2 ..
    have hcomp : ∀ x : ↥(D.iteratedPreimage i),
        ⇑D.disjointUnionMap.base (⇑(D.iteratedPreimageDisjointUnion i).base x) = ⇑(D.opensImpl i).ι.base x := fun x =>
      congrArg (fun f : D.iteratedPreimage i ⟶ T.scheme => ⇑f.base x) (disjointUnionMapEqOpens D i)
    have indepInProof_43 : (Z : Set ↥D.disjointUnionImpl) = (Z' : Set ↥D.disjointUnionImpl) :=
      zIdentity_81 (g := ⇑D.disjointUnionMap.base) (φ := ⇑(D.iteratedPreimageDisjointUnion i).base)
        (ψ := ⇑(D.opensImpl i).ι.base) hcomp hclosed
        (isOpenRange (D.iteratedPreimageDisjointUnion i))
        (TopCat.Hom.hom (D.iteratedPreimageDisjointUnion i).base).continuous
        (injectiveBase (D.opensImpl i).ι)
        (isOpenMapBase (D.opensImpl i).ι)
        Z.3 Z'.3 hIsIrreducibleIdentity hZMembership_5 ⟨y, hy⟩ hsub hclImpl
    exact hlt.ne (SetLike.coe_injective indepInProof_43)
  rw [krullDimSucc_eq_withBotSuccToNat_topologicalKrullDim, krullDimSucc_eq_withBotSuccToNat_topologicalKrullDim]
  exact withBotSuccToNatBound factorialInProof_2 h

end FiniteOpenCoverWithIdeals

end MaxContactReduction

end FunctorialResolution

end
