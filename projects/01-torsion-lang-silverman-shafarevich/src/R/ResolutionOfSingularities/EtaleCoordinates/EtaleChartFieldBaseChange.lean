import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateDivisorSmoothness
import R.ResolutionOfSingularities.EtaleCoordinates.ChartRing
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateSubscheme
import R.ResolutionOfSingularities.LogDerivativeIdeals.EtaleCoordinates
import R.ResolutionOfSingularities.EtaleCoordinates.EtaleChartExistence
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.EtaleCoordinates.SmoothCenterChart
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.EtaleCoordinates.SchemeMorphismProperties
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace FunctorialResolution

section General

variable {k K : Type u} [Field k] [Field K] {φ : CommRingCat.of k ⟶ CommRingCat.of K}
  {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of K)}
  {f : Y ⟶ X}

theorem algebraicGeometryIsAffineHom (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.IsAffineHom f := by
  have hφ : AlgebraicGeometry.IsAffineHom (Spec.map φ) := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsAffineHom) hsq hφ

theorem smooth_of_isPullback_field [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.Smooth q := by
  have hp : AlgebraicGeometry.Smooth p := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @AlgebraicGeometry.Smooth)
    hsq.flip hp

def baseChangeCoords (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : EtaleChart p U m) :
    ULift.{u} (Fin m) → Γ(↑(g ⁻¹ᵁ U), ⊤) :=
  fun i => (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.coordImpl i.down))

theorem baseChangeCoords_apply (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (i : ULift.{u} (Fin m)) :
    baseChangeCoords g c i =
      (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.coordImpl i.down)) :=
  rfl

private theorem presheafMap_eq_id {Z : Scheme.{u}} {A : (Z.Opens)ᵒᵖ} (g : A ⟶ A) :
    Z.presheaf.map g = 𝟙 _ := by
  obtain rfl : g = 𝟙 A := Subsingleton.elim g (𝟙 A)
  exact Z.presheaf.map_id A

private theorem appLE_top_eq_appTop {Z W : Scheme.{u}} (g : Z ⟶ W)
    (e : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤) : g.appLE ⊤ ⊤ e = g.appTop := by
  have h1 : Z.presheaf.map (homOfLE e).op = 𝟙 Γ(Z, ⊤) := presheafMap_eq_id _
  calc g.appLE ⊤ ⊤ e = g.app ⊤ ≫ Z.presheaf.map (homOfLE e).op := rfl
    _ = g.appTop := by rw [h1]; exact Category.comp_id _

private theorem appLEEqTopIso_2 {Z : Scheme.{u}} (A : Z.Opens)
    (e : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A) : A.ι.appLE A ⊤ e = A.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel _ _ _

private theorem appLE_comp_appLEImpl {X₁ X₂ X₃ : Scheme.{u}} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃)
    {A : X₃.Opens} {B : X₂.Opens} {C : X₁.Opens} (e₁ : B ≤ b ⁻¹ᵁ A) (e₂ : C ≤ a ⁻¹ᵁ B)
    (e₃ : C ≤ (a ≫ b) ⁻¹ᵁ A) :
    b.appLE A B e₁ ≫ a.appLE B C e₂ = (a ≫ b).appLE A C e₃ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem appTop_topIso_inv_of_comp_eq {Z W : Scheme.{u}} (g : Z ⟶ W) {A : W.Opens}
    {B : Z.Opens} (e : B ≤ g ⁻¹ᵁ A) (r : B.toScheme ⟶ A.toScheme) (hr : r ≫ A.ι = B.ι ≫ g)
    (x : Γ(W, A)) :
    r.appTop.hom (A.topIso.inv.hom x) = B.topIso.inv.hom ((g.appLE A B e).hom x) := by
  have eA : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A := by intro z _; exact z.2
  have eB : (⊤ : B.toScheme.Opens) ≤ B.ι ⁻¹ᵁ B := by intro z _; exact z.2
  have eTop : (⊤ : B.toScheme.Opens) ≤ r ⁻¹ᵁ (⊤ : A.toScheme.Opens) := by simp
  have e4 : (⊤ : B.toScheme.Opens) ≤ (B.ι ≫ g) ⁻¹ᵁ A := by intro z _; exact e z.2
  have e3Impl : (⊤ : B.toScheme.Opens) ≤ (r ≫ A.ι) ⁻¹ᵁ A := by rw [hr]; exact e4
  have hgen : ∀ m₁ m₂ : B.toScheme ⟶ W, m₁ = m₂ →
      ∀ (k₁ : (⊤ : B.toScheme.Opens) ≤ m₁ ⁻¹ᵁ A) (k₂ : (⊤ : B.toScheme.Opens) ≤ m₂ ⁻¹ᵁ A),
        m₁.appLE A ⊤ k₁ = m₂.appLE A ⊤ k₂ := by
    rintro m₁ m₂ rfl _ _
    rfl
  have key : A.topIso.inv ≫ r.appTop = g.appLE A B e ≫ B.topIso.inv := by
    rw [← appLEEqTopIso_2 A eA, ← appLEEqTopIso_2 B eB,
      ← appLE_top_eq_appTop r eTop, appLE_comp_appLEImpl r A.ι eA eTop e3Impl,
      appLE_comp_appLEImpl B.ι g e eB e4]
    exact hgen _ _ hr e3Impl e4
  have h2 := congrArg (fun ψ : Γ(W, A) ⟶ Γ(B.toScheme, ⊤) => ψ.hom x) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

theorem etale_homOfVector_baseChangeCoords (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : EtaleChart p U m) :
    AlgebraicGeometry.Etale
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (baseChangeCoords f c)) := by
  have hRangeBase : (f ∣_ U) ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f := morphismRestrict_ι f U
  have sq1Impl : IsPullback (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι f := isPullback_morphismRestrict f U
  have sqOuter : IsPullback ((f ⁻¹ᵁ U).ι ≫ q) (f ∣_ U) (Spec.map φ) (U.ι ≫ p) :=
    sq1Impl.flip.paste_horiz hsq
  have hoverImpl : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (baseChangeCoords f c)
      ≫ affineSpaceFinToSpec K m = (f ⁻¹ᵁ U).ι ≫ q := AffineSpace.homOfVector_over _ _
  have hmo : AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) ≫ affineSpaceFinToSpec k m
      = affineSpaceFinToSpec K m ≫ Spec.map φ := by simp
  have tsq : IsPullback (affineSpaceFinToSpec K m)
      (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) (Spec.map φ) (affineSpaceFinToSpec k m) :=
    (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) (Spec.map φ)).flip
  have hL2 : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (baseChangeCoords f c)
        ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) ≫ affineSpaceFinToSpec k m
      = (f ⁻¹ᵁ U).ι ≫ q ≫ Spec.map φ := by
    rw [Category.assoc, hmo, ← Category.assoc, hoverImpl, Category.assoc]
  have hR2Impl : ((f ∣_ U) ≫ c.map) ≫ affineSpaceFinToSpec k m = (f ⁻¹ᵁ U).ι ≫ f ≫ p := by
    rw [Category.assoc, c.comp_struct, ← Category.assoc, hRangeBase, Category.assoc]
  have ecomm : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (baseChangeCoords f c)
      ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) = (f ∣_ U) ≫ c.map := by
    refine AffineSpace.hom_ext ?_ ?_
    · refine hL2.trans ?_
      rw [hsq.w]
      exact hR2Impl.symm
    · intro i
      have hmcImpl : (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = AffineSpace.coord (Spec (CommRingCat.of K)) i := by simp
      have hhv : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q)
            (baseChangeCoords f c)).appTop.hom
              (AffineSpace.coord (Spec (CommRingCat.of K)) i)
          = baseChangeCoords f c i :=
        AffineSpace.homOfVector_appTop_coord _ _ i
      have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = U.topIso.inv.hom (c.coordImpl i.down) := by
        rw [EtaleChart.coord_def]
        exact (CommRingCat.inv_hom_apply ..).symm
      simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
        RingHom.comp_apply]
      rw [hmcImpl, hhv, hc, baseChangeCoords_apply]
      exact (appTop_topIso_inv_of_comp_eq (A := U) (B := f ⁻¹ᵁ U) f le_rfl (f ∣_ U) hRangeBase
        (c.coordImpl i.down)).symm
  have sqBig : IsPullback
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (baseChangeCoords f c)
        ≫ affineSpaceFinToSpec K m) (f ∣_ U) (Spec.map φ) (c.map ≫ affineSpaceFinToSpec k m) := by
    rw [hoverImpl, c.comp_struct]
    exact sqOuter
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Etale) (sqBig.of_right ecomm tsq).flip c.isEtale

def EtaleChart.baseChangeImpl_4 {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (hsq : IsPullback q f (Spec.map φ) p) : EtaleChart q (f ⁻¹ᵁ U) m :=
  EtaleChart.ofCoords q (f ⁻¹ᵁ U) (baseChangeCoords f c)
    (etale_homOfVector_baseChangeCoords hsq c)

theorem EtaleChart.baseChange_mapImpl {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.baseChangeImpl_4 hsq).map =
      AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (baseChangeCoords f c) :=
  EtaleChart.ofCoords_map q (f ⁻¹ᵁ U) (baseChangeCoords f c)
    (etale_homOfVector_baseChangeCoords hsq c)

private theorem topIsoEqAppLE {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) :
    U.topIso.inv ≫ (g.resLE U V hgU).appTop = g.appLE U V hgU ≫ V.topIso.inv := by
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]

private theorem resLEEqTopIso {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) (x : Γ(A, U)) :
    (g.resLE U V hgU).appTop.hom (U.topIso.inv.hom x)
      = V.topIso.inv.hom ((g.appLE U V hgU).hom x) := by
  have h := congrArg (fun u : Γ(A, U) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom u x)
    (topIsoEqAppLE g hgU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h

theorem EtaleChart.baseChangeEqResLE {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.baseChangeImpl_4 hsq).map ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) =
      f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map := by
  rw [EtaleChart.baseChange_mapImpl c hsq]
  apply AffineSpace.hom_ext
  · simp [hsq.w, EtaleChart.comp_struct]
  · intro i
    have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = U.topIso.inv.hom (c.coordImpl i.down) := by
      rw [EtaleChart.coord_def]
      exact (CommRingCat.inv_hom_apply ..).symm
    have hL : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (baseChangeCoords f c) ≫
          AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = baseChangeCoords f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [AffineSpace.map_appTop_coord]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    have hR : (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = baseChangeCoords f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [hc, baseChangeCoords_apply]
      exact resLEEqTopIso f le_rfl (c.coordImpl i.down)
    exact hL.trans hR.symm

@[simp] theorem EtaleChart.baseChange_coord {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (hsq : IsPullback q f (Spec.map φ) p) (j : Fin m) :
    (c.baseChangeImpl_4 hsq).coordImpl j = (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.coordImpl j) := by
  have h1 := AffineSpace.homOfVector_appTop_coord ((f ⁻¹ᵁ U).ι ≫ q) (baseChangeCoords f c)
    (ULift.up j : ULift.{u} (Fin m))
  rw [EtaleChart.coord_def, EtaleChart.baseChange_mapImpl, h1,
    baseChangeCoords_apply f c (ULift.up j : ULift.{u} (Fin m))]
  exact CommRingCat.hom_inv_apply ..

private theorem presheafIdentity_8 {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ}
    (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ D) (g₄ : D ⟶ C) (x : Z.presheaf.obj A) :
    (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x) := by
  have h1 : (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map (g₁ ≫ g₂)).hom x := by
    rw [Functor.map_comp]; rfl
  have h2 : (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x)
      = (Z.presheaf.map (g₃ ≫ g₄)).hom x := by
    rw [Functor.map_comp]; rfl
  rw [h1, h2, AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel Z (g₁ ≫ g₂) (g₃ ≫ g₄)]

private theorem appLE_of_le_eq_appLE_comp_presheaf_map {Z W : Scheme.{u}} (g : Z ⟶ W) (A : W.Opens)
    (B C : Z.Opens) (e : B ≤ g ⁻¹ᵁ A) (hCB : C ≤ B) (hCA : C ≤ g ⁻¹ᵁ A) :
    g.appLE A C hCA = g.appLE A B e ≫ Z.presheaf.map (homOfLE hCB).op := by
  have hL : g.appLE A C hCA = g.app A ≫ Z.presheaf.map (homOfLE hCA).op := rfl
  have hR : g.appLE A B e = g.app A ≫ Z.presheaf.map (homOfLE e).op := rfl
  have hmapImpl : Z.presheaf.map ((homOfLE e).op ≫ (homOfLE hCB).op)
      = Z.presheaf.map (homOfLE hCA).op :=
    AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel _ _ _
  rw [hL, hR, Category.assoc, ← Functor.map_comp, hmapImpl]

theorem exists_etaleChart_of_isPullback (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : EtaleChart p U m) (y : ↥Y) (hy : f.base y ∈ U) :
    ∃ (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ U) (c' : EtaleChart q V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m, c'.coordImpl j = (f.appLE U V hV).hom (c.coordImpl j) := by
  have hymemImpl : y ∈ (f ⁻¹ᵁ U : Y.Opens) := hy
  obtain ⟨V, hVaff, hyV, hVsub⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hymemImpl
  have hV : V ≤ f ⁻¹ᵁ U := hVsub
  refine ⟨V, hV, (c.baseChangeImpl_4 hsq).restrictImpl hV, hVaff, hyV, fun j => ?_⟩
  have happ : f.appLE U V hV
      = f.appLE U (f ⁻¹ᵁ U) le_rfl ≫ Y.presheaf.map (homOfLE hV).op :=
    appLE_of_le_eq_appLE_comp_presheaf_map f U (f ⁻¹ᵁ U) V le_rfl hV hV
  have h2 : (f.appLE U V hV).hom (c.coordImpl j)
      = (Y.presheaf.map (homOfLE hV).op).hom
          ((f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.coordImpl j)) := by
    rw [happ]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [EtaleChart.coord_restrict (c.baseChangeImpl_4 hsq) hV j,
    EtaleChart.baseChange_coord c hsq j]
  exact h2.symm

private theorem restrictIdeal_eq_top_of_ideal_eq_top {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    restrictIdeal D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  apply AlgebraicGeometry.Scheme.IdealSheafData.ext_of_isAffine
  rw [restrictIdealEqComap,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD, Ideal.map_top]
  simp

private theorem idealEqTop_2 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : restrictIdeal D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  have hD' : D.comap V.ι = ⊤ := by
    rw [← restrictIdealEqComap]
    exact hD
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD']
    simp
  rw [appLEEqTopIso_2] at h1
  have hidImpl : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
  have h2 : Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom (D.ideal ⟨V, hV⟩))
      = D.ideal ⟨V, hV⟩ := by
    rw [Ideal.map_map, hidImpl, Ideal.map_id]
  rw [h1, Ideal.map_top] at h2
  exact h2.symm

theorem inStrictNormalCrossingPositionAt_comap_of_isPullback (hsq : IsPullback q f (Spec.map φ) p)
    (E : List X.IdealSheafData) (y : ↥Y) (hy : InStrictNormalCrossingPositionAt p E (f.base y)) :
    InStrictNormalCrossingPositionAt q (E.map fun D => D.comap f) y := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hy.exists_etaleChart
  obtain ⟨W, hW, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', hVaff, hyV, hcoord⟩ :=
    exists_etaleChart_of_isPullback hsq (c.restrictImpl hWU) y hxW
  refine inStrictNormalCrossingPositionAt_of_exists_etaleChart ⟨V, hyV, m, c', a, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    simp only [List.length_map] at hi hj
    exact hinj i hi j hj t h1 h2
  · intro i hi hai
    have hiE : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hiE).comap f := by simp
    rw [hgi]
    have h1 : restrictIdeal (E[i]'hiE) W = ⊤ :=
      restrictIdeal_eq_top_of_le (E[i]'hiE) hWU (hnone i hiE hai)
    have h2 : (E[i]'hiE).ideal ⟨W, hW⟩ = ⊤ :=
      idealEqTop_2 hW (E[i]'hiE) h1
    refine restrictIdeal_eq_top_of_ideal_eq_top hVaff ((E[i]'hiE).comap f) ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE (E[i]'hiE) f
      ⟨W, hW⟩ ⟨V, hVaff⟩ hVW, h2, Ideal.map_top]
  · intro i hi t hai
    have hiE : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hiE).comap f := by simp
    rw [hgi]
    have h1 : restrictIdeal (E[i]'hiE) W = (c.restrictImpl hWU).coordIdeal {t} :=
      restrictIdeal_eq_restrict_coordIdeal_of_le hWU c (E[i]'hiE) {t} (hsome i hiE t hai)
    have h2 : (E[i]'hiE).ideal ⟨W, hW⟩
        = Ideal.span ((c.restrictImpl hWU).coordImpl '' ((({t} : Finset (Fin m))) : Set (Fin m))) :=
      EtaleChart.ideal_eq_span_coord (c.restrictImpl hWU) hW (E[i]'hiE) {t} h1
    refine restrictIdeal_eq_coordIdeal_of_ideal_eq_span hVaff c' ((E[i]'hiE).comap f) {t} ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_span_image (E[i]'hiE) f
      ⟨W, hW⟩ ⟨V, hVaff⟩ hVW _ h2]
    congr 1
    rw [Set.image_image]
    exact Set.image_congr fun j _ => (hcoord j).symm

theorem isSmoothDivisor_comap_of_isPullback_field [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : InStrictNormalCrossingPosition p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    IsSmoothDivisor q (D.comap f) := by
  obtain ⟨i, hi, hEi⟩ := List.mem_iff_getElem.1 hD
  refine isSmoothDivisor_of_locally_coordIdeal (D.comap f) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ :=
    (((inStrictNormalCrossingPosition_iff p E).1 hE).2 (f.base y)).exists_etaleChart
  obtain ⟨W, hWaff, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', hVaff, hyV, hcoord⟩ :=
    exists_etaleChart_of_isPullback hsq (c.restrictImpl hWU) y hxW
  have hcomap : (D.comap f).ideal ⟨V, hVaff⟩
      = Ideal.map (f.appLE W V hVW).hom (D.ideal ⟨W, hWaff⟩) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE D f ⟨W, hWaff⟩
      ⟨V, hVaff⟩ hVW
  refine ⟨V, hyV, m, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [hEi] at h1
      have h2 : restrictIdeal D W = ⊤ := restrictIdeal_eq_top_of_le D hWU h1
      have h3 : D.ideal ⟨W, hWaff⟩ = ⊤ := idealEqTop_2 hWaff D h2
      rw [h3, Ideal.map_top] at hcomap
      exact restrictIdeal_eq_top_of_ideal_eq_top hVaff (D.comap f) hcomap
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h1 := hsome i hi t hai
      rw [hEi] at h1
      have h2 : restrictIdeal D W = (c.restrictImpl hWU).coordIdeal {t} :=
        restrictIdeal_eq_restrict_coordIdeal_of_le hWU c D {t} h1
      have h3 : D.ideal ⟨W, hWaff⟩
          = Ideal.span ((c.restrictImpl hWU).coordImpl '' ((({t} : Finset (Fin m)) : Finset (Fin m)) :
              Set (Fin m))) :=
        EtaleChart.ideal_eq_span_coord (c.restrictImpl hWU) hWaff D {t} h2
      refine restrictIdeal_eq_coordIdeal_of_ideal_eq_span hVaff c' (D.comap f) {t} ?_
      rw [hcomap, h3, Ideal.map_span, Set.image_image]
      exact congrArg Ideal.span (Set.image_congr fun j _ => (hcoord j).symm)

theorem inStrictNormalCrossingPosition_comap_of_isPullback [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : InStrictNormalCrossingPosition p E) :
    InStrictNormalCrossingPosition q (E.map fun D => D.comap f) := by
  rw [inStrictNormalCrossingPosition_iff]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, hFactorialIdentity, rfl⟩ := hD
    exact isSmoothDivisor_comap_of_isPullback_field hsq E hE D₀ hFactorialIdentity
  · intro y
    exact inStrictNormalCrossingPositionAt_comap_of_isPullback hsq E y
      (((inStrictNormalCrossingPosition_iff p E).1 hE).2 (f.base y))

private theorem restrictIdeal_comap_preimage_eq_top {A B : Scheme.{u}} (g : A ⟶ B) {W : B.Opens}
    (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ W)
    (D : B.IdealSheafData) (hD : restrictIdeal D W = ⊤) :
    restrictIdeal (D.comap g) V = ⊤ := by
  refine restrictIdeal_eq_top_of_ideal_eq_top hV (D.comap g) ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    idealEqTop_2 hW D hD, Ideal.map_top]

private theorem restrictIdealEqCoordIdeal {A B : Scheme.{u}} {AddSubgroupDiffDifferentiableData repEqZero : Type u} [Field AddSubgroupDiffDifferentiableData]
    [Field repEqZero] {pB : B ⟶ Spec (CommRingCat.of AddSubgroupDiffDifferentiableData)} {pAImpl : A ⟶ Spec (CommRingCat.of repEqZero)}
    (g : A ⟶ B) {W : B.Opens} (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V)
    (e : V ≤ g ⁻¹ᵁ W) {n : ℕ} (cW : EtaleChart pB W n) (cVImpl : EtaleChart pAImpl V n)
    (hcoord : ∀ j : Fin n, cVImpl.coordImpl j = (g.appLE W V e).hom (cW.coordImpl j))
    (D : B.IdealSheafData) (T : Finset (Fin n)) (hD : restrictIdeal D W = cW.coordIdeal T) :
    restrictIdeal (D.comap g) V = cVImpl.coordIdeal T := by
  have hspanImpl : D.ideal ⟨W, hW⟩ = Ideal.span (cW.coordImpl '' (T : Set (Fin n))) :=
    EtaleChart.ideal_eq_span_coord cW hW D T hD
  refine restrictIdeal_eq_coordIdeal_of_ideal_eq_span hV cVImpl (D.comap g) T ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    hspanImpl, Ideal.map_span, Set.image_image]
  exact congrArg Ideal.span (Set.image_congr fun j _ => (hcoord j).symm)

theorem hasStrictNormalCrossingsWithGt_2 (hsq : IsPullback q f (Spec.map φ) p)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hZImpl : HasStrictNormalCrossingsWith p Z E) :
    HasStrictNormalCrossingsWith q (Z.comap f) (E.map fun D => D.comap f) := by
  refine hasStrictNormalCrossingsWith_of_forall_exists_etaleChart ?_
  intro y hy
  have hx : f.base y ∈ Z.support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
    exact hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := hZImpl.exists_etaleChart hx
  obtain ⟨W, hWaff, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVleImpl, c', hVaff, hyV, hcoord⟩ :=
    exists_etaleChart_of_isPullback hsq (c.restrictImpl hWU) y hxW
  refine ⟨V, hyV, m, c', a, S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    exact hinj i (by simpa using hi) j (by simpa using hj) t h1 h2
  · intro i hi hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact restrictIdeal_comap_preimage_eq_top f hWaff hVaff hVleImpl _
      (restrictIdeal_eq_top_of_le _ hWU (hnone i hi' hai))
  · intro i hi t hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact restrictIdealEqCoordIdeal f hWaff hVaff hVleImpl (c.restrictImpl hWU) c' hcoord _ {t}
      (restrictIdeal_eq_restrict_coordIdeal_of_le hWU c _ {t} (hsome i hi' t hai))
  · exact restrictIdealEqCoordIdeal f hWaff hVaff hVleImpl (c.restrictImpl hWU) c' hcoord Z S
      (restrictIdeal_eq_restrict_coordIdeal_of_le hWU c Z S hZU)

end General

section Chosen

theorem isPullback_pullback_specMap {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    IsPullback (pullback.snd p (Spec.map φ)) (pullback.fst p (Spec.map φ)) (Spec.map φ) p :=
  (IsPullback.of_hasPullback p (Spec.map φ)).flip

theorem smooth_pullbackSnd_specMap {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    AlgebraicGeometry.Smooth (pullback.snd p (Spec.map φ)) :=
  smooth_of_isPullback_field (isPullback_pullback_specMap p φ)

theorem exists_etaleChart_pullback_specMap {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    {U : X.Opens} {m : ℕ} (c : EtaleChart p U m) (y : ↥(pullback p (Spec.map φ)))
    (hy : (pullback.fst p (Spec.map φ)).base y ∈ U) :
    ∃ (V : (pullback p (Spec.map φ)).Opens) (hV : V ≤ pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
      (c' : EtaleChart (pullback.snd p (Spec.map φ)) V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.coordImpl j = ((pullback.fst p (Spec.map φ)).appLE U V hV).hom (c.coordImpl j) :=
  exists_etaleChart_of_isPullback (isPullback_pullback_specMap p φ) c y hy

theorem inStrictNormalCrossingPosition_comap_pullback_specMap_2 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (y : ↥(pullback p (Spec.map φ)))
    (hy : InStrictNormalCrossingPositionAt p E ((pullback.fst p (Spec.map φ)).base y)) :
    InStrictNormalCrossingPositionAt (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) y :=
  inStrictNormalCrossingPositionAt_comap_of_isPullback (isPullback_pullback_specMap p φ) E y hy

theorem inStrictNormalCrossingPosition_comap_pullback_specMap {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : InStrictNormalCrossingPosition p E) :
    InStrictNormalCrossingPosition (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  inStrictNormalCrossingPosition_comap_of_isPullback (isPullback_pullback_specMap p φ) E hE

theorem isSmoothDivisorPullback {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : InStrictNormalCrossingPosition p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    IsSmoothDivisor (pullback.snd p (Spec.map φ)) (D.comap (pullback.fst p (Spec.map φ))) :=
  isSmoothDivisor_comap_of_isPullback_field (isPullback_pullback_specMap p φ) E hE D hD

theorem hasStrictNormalCrossingsWithGt_3 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hZImpl : HasStrictNormalCrossingsWith p Z E) :
    HasStrictNormalCrossingsWith (pullback.snd p (Spec.map φ)) (Z.comap (pullback.fst p (Spec.map φ)))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  hasStrictNormalCrossingsWithGt_2 (isPullback_pullback_specMap p φ) Z E hZImpl

end Chosen

end FunctorialResolution
