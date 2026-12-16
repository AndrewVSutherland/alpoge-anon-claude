import Mathlib
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.EtaleCoordinates.IsClopenIrreducibleComponentOfSmooth
import R.BlowupsOfSchemes.EmbeddedResolution.ExistsIsoSubschemeVanishingIdealOfIsClosed
import R.ResolutionOfSingularities.EtaleCoordinates.OpenImmersionAppLE
import R.ResolutionOfSingularities.EtaleCoordinates.SchemeMorphismProperties
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

def openSubschemeKer {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens) :
    X.IdealSheafData :=
  (Scheme.Opens.ι W ≫ Z.subschemeι).ker

theorem openSubschemeKer_eq_ker {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens) :
    openSubschemeKer Z W = (Scheme.Opens.ι W ≫ Z.subschemeι).ker := rfl

theorem support_openSubschemeKer {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens)
    (hW : IsClosed (W : Set Z.subscheme)) :
    ((openSubschemeKer Z W).support : Set X) = ⇑Z.subschemeι.base '' (W : Set Z.subscheme) := by
  have hTopologyIdentity : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have hrangeW : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have hQuasiCompactEqBy_3 : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun U _ hUc => ?_⟩
    refine hTopologyIdentity.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, hrangeW]
    exact hUc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have hclosed : IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
    Z.subschemeι.isClosedEmbedding.isClosedMap _ hW
  have hcomp : ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base
      = ⇑Z.subschemeι.base ∘ ⇑(Scheme.Opens.ι W).base := rfl
  have hrange : Set.range ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base
      = ⇑Z.subschemeι.base '' (W : Set Z.subscheme) := by
    rw [hcomp, Set.range_comp, hrangeW]
  rw [openSubschemeKer_eq_ker, Scheme.Hom.support_ker]
  show closure (Set.range ⇑(Scheme.Opens.ι W ≫ Z.subschemeι).base)
      = ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  rw [hrange]
  exact hclosed.closure_eq

private theorem isIsoEqScheme {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) :
    ∃ e : W.toScheme ⟶ (openSubschemeKer Z W).subscheme, IsIso e ∧
      e ≫ (openSubschemeKer Z W).subschemeι = Scheme.Opens.ι W ≫ Z.subschemeι := by
  have : IsClosedImmersion (Scheme.Opens.ι W) := W.isClosedImmersion_2 hW
  have : IsClosedImmersion (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have hkerImpl : (Scheme.Opens.ι W ≫ Z.subschemeι).ker = (openSubschemeKer Z W).subschemeι.ker :=
    (Scheme.IdealSheafData.ker_subschemeι (openSubschemeKer Z W)).symm
  refine ⟨IsClosedImmersion.lift (openSubschemeKer Z W).subschemeι
      (Scheme.Opens.ι W ≫ Z.subschemeι) (le_of_eq hkerImpl.symm), ?_,
    IsClosedImmersion.lift_fac _ _ _⟩
  exact IsClosedImmersion.isIso_of_ker_eq (Scheme.Opens.ι W ≫ Z.subschemeι)
    (openSubschemeKer Z W).subschemeι _ (IsClosedImmersion.lift_fac _ _ _) hkerImpl

theorem smoothOpenSubschemeKer {X S : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (g : X ⟶ S)
    [Smooth (Z.subschemeι ≫ g)] :
    Smooth ((openSubschemeKer Z W).subschemeι ≫ g) := by
  obtain ⟨e, he, hfac⟩ := isIsoEqScheme Z W hW
  have := he
  have hsmImpl : Smooth (Scheme.Opens.ι W ≫ Z.subschemeι ≫ g) := inferInstance
  have hfac2 : inv e ≫ Scheme.Opens.ι W ≫ Z.subschemeι ≫ g
      = (openSubschemeKer Z W).subschemeι ≫ g := by
    rw [← Category.assoc (Scheme.Opens.ι W) Z.subschemeι g, ← hfac, Category.assoc,
      IsIso.inv_hom_id_assoc]
  have key : Smooth (inv e ≫ Scheme.Opens.ι W ≫ Z.subschemeι ≫ g) := inferInstance
  rwa [hfac2] at key

private theorem comapEqLimits {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) :
    I.comap f = (Limits.pullback.fst f I.subschemeι).ker := rfl

private theorem comapEqSubscheme {T : Scheme.{u}} (K : T.IdealSheafData)
    (V : T.Opens) : K.comap (Scheme.Opens.ι V) = (K.subschemeι ∣_ V).ker := by
  have h := isPullback_morphismRestrict K.subschemeι V
  have hfac : h.isoPullback.hom ≫ Limits.pullback.fst (Scheme.Opens.ι V) K.subschemeι
      = K.subschemeι ∣_ V := h.isoPullback_hom_fst
  rw [comapEqLimits, ← hfac, Scheme.Hom.ker_comp_of_isIso]

private theorem schemeEqO_2 {Y : Scheme.{u}} (V O : Y.Opens) (h : O ≤ V) :
    Scheme.Opens.ι V ''ᵁ (Scheme.Opens.ι V ⁻¹ᵁ O) = O := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  refine inf_eq_right.mpr ?_
  intro x hx
  show x ∈ Set.range ⇑(Scheme.Opens.ι V).base
  rw [Scheme.Opens.range_ι]
  exact h hx

private theorem injectiveCommRingCat {Y : Scheme.{u}} (V O : Y.Opens) (h : O ≤ V) :
    Function.Injective (CommRingCat.Hom.hom ((Scheme.Opens.ι V).app O)) := by
  have hb := AlgebraicGeometry.IsOpenImmersion.bijective_appLE_of_image_eq (Scheme.Opens.ι V) O
    (Scheme.Opens.ι V ⁻¹ᵁ O) le_rfl (schemeEqO_2 V O h)
  rw [Scheme.Hom.app_eq_appLE]
  exact hb.1

private theorem ringHomEqIdeal_4 {Y T : Scheme.{u}} (m : Y ⟶ T) (V : T.Opens)
    (P : V.toScheme.affineOpens)
    (e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) :
    RingHom.ker (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
      = Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V)
            (Scheme.Opens.ι V ''ᵁ P.1) P.1 e))
          (RingHom.ker (CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1)))) := by
  have hpre : Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι V).preimage_image_eq P.1
  have hpre2 : ((m ∣_ V) ⁻¹ᵁ P.1)
      = Scheme.Opens.ι (m ⁻¹ᵁ V) ⁻¹ᵁ (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) := by
    rw [← Scheme.Hom.comp_preimage, ← morphismRestrict_ι, Scheme.Hom.comp_preimage, hpre]
  have hQV : (Scheme.Opens.ι V ''ᵁ P.1) ≤ V := Scheme.Opens.ι_image_le ..
  have hle : m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) ≤ m ⁻¹ᵁ V := fun x hx => hQV hx
  have himgImpl : Scheme.Opens.ι (m ⁻¹ᵁ V) ''ᵁ ((m ∣_ V) ⁻¹ᵁ P.1)
      = m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) := by
    rw [hpre2]
    exact schemeEqO_2 (m ⁻¹ᵁ V) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) hle
  have hbij := AlgebraicGeometry.IsOpenImmersion.bijective_appLE_of_image_eq (Scheme.Opens.ι V)
    (Scheme.Opens.ι V ''ᵁ P.1) P.1 e rfl
  have hinj := (AlgebraicGeometry.IsOpenImmersion.bijective_appLE_of_image_eq
    (Scheme.Opens.ι (m ⁻¹ᵁ V)) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1))
    ((m ∣_ V) ⁻¹ᵁ P.1) hpre2.le himgImpl).1
  have hsq : Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e ≫
        (m ∣_ V).app P.1
      = m.app (Scheme.Opens.ι V ''ᵁ P.1) ≫
        Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) hpre2.le := by
    rw [Scheme.Hom.app_eq_appLE (m ∣_ V), Scheme.Hom.app_eq_appLE m,
      Scheme.Hom.appLE_comp_appLE (m ∣_ V) (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1
        ((m ∣_ V) ⁻¹ᵁ P.1) e le_rfl,
      Scheme.Hom.appLE_comp_appLE (Scheme.Opens.ι (m ⁻¹ᵁ V)) m (Scheme.Opens.ι V ''ᵁ P.1)
        (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) le_rfl hpre2.le]
    exact AlgebraicGeometry.Scheme.Hom.appLE_congr_hom (morphismRestrict_ι m V) _ _ _ _
  have hsqrImpl : ∀ x, (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e)) x)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) hpre2.le))
        ((CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1))) x) := by
    intro x
    have h' := congrArg (fun mm => (CommRingCat.Hom.hom mm) x) hsq
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h'
  refine le_antisymm ?_ ?_
  · intro y hy
    rw [RingHom.mem_ker] at hy
    obtain ⟨x, rfl⟩ := hbij.2 y
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker]
    apply hinj
    rw [← hsqrImpl x, hy, map_zero]
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, hsqrImpl x]
    rw [RingHom.mem_ker] at hx
    rw [hx, map_zero]

theorem restrictIdeal_openSubschemeKer_of_preimage_le {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (U : X.Opens)
    (hU : (Z.subschemeι ⁻¹ᵁ U) ≤ W) :
    restrictIdeal (openSubschemeKer Z W) U = restrictIdeal Z U := by
  have hTopologyIdentity : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have hrangeW : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have hQuasiCompactEqBy_3 : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun V _ hVc => ?_⟩
    refine hTopologyIdentity.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, hrangeW]
    exact hVc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have hqc1 : QuasiCompact ((openSubschemeKer Z W).subschemeι ∣_ U) := inferInstance
  have hqc2 : QuasiCompact (Z.subschemeι ∣_ U) := inferInstance
  rw [restrictIdealEqComap (openSubschemeKer Z W) U, restrictIdealEqComap Z U,
    comapEqSubscheme (openSubschemeKer Z W) U,
    comapEqSubscheme Z U]
  refine Scheme.IdealSheafData.ext ?_
  funext P
  have hQaff : IsAffineOpen (Scheme.Opens.ι U ''ᵁ P.1) :=
    P.2.image_of_isOpenImmersion (Scheme.Opens.ι U)
  have hpre : Scheme.Opens.ι U ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι U).preimage_image_eq P.1
  have e : P.1 ≤ Scheme.Opens.ι U ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1) := hpre.ge
  have mvPowerSeriesPderiv_2 : (Scheme.Opens.ι U ''ᵁ P.1) ≤ U := Scheme.Opens.ι_image_le ..
  have hmono : (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) ≤ (Z.subschemeι ⁻¹ᵁ U) :=
    fun x hx => mvPowerSeriesPderiv_2 hx
  have hOW : (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) ≤ W := le_trans hmono hU
  have hSubschemeIdentity := injectiveCommRingCat W (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)) hOW
  have hRingHomKer : RingHom.ker (CommRingCat.Hom.hom
        ((openSubschemeKer Z W).subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1)))
      = RingHom.ker (CommRingCat.Hom.hom
        ((Scheme.Opens.ι W ≫ Z.subschemeι).app (Scheme.Opens.ι U ''ᵁ P.1))) := by
    have h1 := AlgebraicGeometry.Scheme.Hom.ker_apply (openSubschemeKer Z W).subschemeι
      ⟨Scheme.Opens.ι U ''ᵁ P.1, hQaff⟩
    have h2 := AlgebraicGeometry.Scheme.Hom.ker_apply (Scheme.Opens.ι W ≫ Z.subschemeι)
      ⟨Scheme.Opens.ι U ''ᵁ P.1, hQaff⟩
    rw [Scheme.IdealSheafData.ker_subschemeι] at h1
    rw [← h1, ← h2, openSubschemeKer_eq_ker]
  have hmainImpl : RingHom.ker (CommRingCat.Hom.hom
        ((openSubschemeKer Z W).subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1)))
      = RingHom.ker (CommRingCat.Hom.hom
        (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1))) := by
    rw [hRingHomKer]
    ext x
    have hfac : (CommRingCat.Hom.hom
          ((Scheme.Opens.ι W ≫ Z.subschemeι).app (Scheme.Opens.ι U ''ᵁ P.1))) x
        = (CommRingCat.Hom.hom ((Scheme.Opens.ι W).app
            (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1))))
          ((CommRingCat.Hom.hom (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1))) x) := by
      show (CommRingCat.Hom.hom (Z.subschemeι.app (Scheme.Opens.ι U ''ᵁ P.1) ≫
        (Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ (Scheme.Opens.ι U ''ᵁ P.1)))) x = _
      rw [CommRingCat.hom_comp, RingHom.comp_apply]
    simp only [RingHom.mem_ker, hfac]
    constructor
    · intro hx
      exact hSubschemeIdentity (hx.trans (map_zero _).symm)
    · intro hx
      exact (congrArg _ hx).trans (map_zero _)
  rw [AlgebraicGeometry.Scheme.Hom.ker_apply ((openSubschemeKer Z W).subschemeι ∣_ U) P,
    AlgebraicGeometry.Scheme.Hom.ker_apply (Z.subschemeι ∣_ U) P,
    ringHomEqIdeal_4 (openSubschemeKer Z W).subschemeι U P e,
    ringHomEqIdeal_4 Z.subschemeι U P e, hmainImpl]

private theorem subsingletonPresheaf {Y : Scheme.{u}} (V : Y.Opens)
    (hV : V = ⊥) : Subsingleton ↥(Y.presheaf.obj (Opposite.op V)) := by
  have h : CategoryTheory.Limits.IsTerminal (Y.presheaf.obj (Opposite.op V)) :=
    Y.sheaf.isTerminalOfEqEmpty hV
  exact CommRingCat.subsingleton_of_isTerminal h

theorem restrictIdeal_openSubschemeKer_eq_top {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (U : X.Opens)
    (hU : ∀ w : Z.subscheme, w ∈ W → Z.subschemeι.base w ∉ U) :
    restrictIdeal (openSubschemeKer Z W) U = ⊤ := by
  have hnot : ∀ y : (openSubschemeKer Z W).subscheme,
      (openSubschemeKer Z W).subschemeι.base y ∉ U := by
    intro y hy
    have hmem : (openSubschemeKer Z W).subschemeι.base y ∈ ((openSubschemeKer Z W).support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self y
    rw [support_openSubschemeKer Z W hW] at hmem
    obtain ⟨w, hWBound, hw⟩ := hmem
    refine hU w hWBound ?_
    rw [hw]
    exact hy
  have hempty : ∀ _y : ((openSubschemeKer Z W).subschemeι ⁻¹ᵁ U).toScheme, False := by
    intro y
    have h1 : (Scheme.Opens.ι ((openSubschemeKer Z W).subschemeι ⁻¹ᵁ U)).base y ∈
        ((openSubschemeKer Z W).subschemeι ⁻¹ᵁ U : Set (openSubschemeKer Z W).subscheme) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self y
    exact hnot _ h1
  have hOEqBot : ∀ O : (((openSubschemeKer Z W).subschemeι ⁻¹ᵁ U).toScheme).Opens, O = ⊥ := by
    intro O
    refine le_antisymm ?_ bot_le
    intro y _
    exact (hempty y).elim
  have hQuasiCompactEqBy_2 : QuasiCompact ((openSubschemeKer Z W).subschemeι ∣_ U) := by
    refine ⟨fun O _ _ => ?_⟩
    have hE : (⇑((openSubschemeKer Z W).subschemeι ∣_ U).base ⁻¹' O) = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro _
      exact hempty y
    rw [hE]
    exact isCompact_empty
  rw [restrictIdealEqComap, comapEqSubscheme (openSubschemeKer Z W) U]
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have hkerImpl : RingHom.ker (CommRingCat.Hom.hom
      (((openSubschemeKer Z W).subschemeι ∣_ U).app V.1)) = ⊤ := by
    have := subsingletonPresheaf
      (((openSubschemeKer Z W).subschemeι ∣_ U) ⁻¹ᵁ V.1) (hOEqBot _)
    rw [Ideal.eq_top_iff_one, RingHom.mem_ker]
    exact Subsingleton.elim _ _
  rw [AlgebraicGeometry.Scheme.Hom.ker_apply ((openSubschemeKer Z W).subschemeι ∣_ U) V, hkerImpl]
  simp

theorem subschemeLeW {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (x : X)
    (hx : x ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :
    ∃ U : X.Opens, x ∈ U ∧ (Z.subschemeι ⁻¹ᵁ U) ≤ W := by
  have hind : Topology.IsInducing ⇑Z.subschemeι.base :=
    Z.subschemeι.isEmbedding.toIsInducing
  obtain ⟨t, ht, hteqImpl⟩ := hind.isOpen_iff.mp W.isOpen
  obtain ⟨w, hw, rfl⟩ := hx
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · have hwt : w ∈ ⇑Z.subschemeι.base ⁻¹' t := by
      rw [hteqImpl]
      exact hw
    exact hwt
  · intro y hy
    have hy' : y ∈ ⇑Z.subschemeι.base ⁻¹' t := hy
    rw [hteqImpl] at hy'
    exact hy'

theorem exists_opens_notMem_image {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) (x : X)
    (hx : x ∉ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ w : Z.subscheme, w ∈ W → Z.subschemeι.base w ∉ U := by
  have hclosed : IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
    Z.subschemeι.isClosedEmbedding.isClosedMap _ hW
  refine ⟨⟨(⇑Z.subschemeι.base '' (W : Set Z.subscheme))ᶜ, hclosed.isOpen_compl⟩, hx, ?_⟩
  intro w hw hmem
  exact hmem ⟨w, hw, rfl⟩

private theorem ringHomIdentity_12 {X : Scheme.{u}} (Z : X.IdealSheafData) (W : Z.subscheme.Opens)
    (V : X.Opens) (hVW : (Z.subschemeι ⁻¹ᵁ V) ≤ W) :
    RingHom.ker (CommRingCat.Hom.hom ((Scheme.Opens.ι W ≫ Z.subschemeι).app V))
      = RingHom.ker (CommRingCat.Hom.hom (Z.subschemeι.app V)) := by
  have hSubschemeIdentity := injectiveCommRingCat W (Z.subschemeι ⁻¹ᵁ V) hVW
  ext a
  have hfac : (CommRingCat.Hom.hom ((Scheme.Opens.ι W ≫ Z.subschemeι).app V)) a
      = (CommRingCat.Hom.hom ((Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ V)))
        ((CommRingCat.Hom.hom (Z.subschemeι.app V)) a) := by
    show (CommRingCat.Hom.hom (Z.subschemeι.app V ≫
      (Scheme.Opens.ι W).app (Z.subschemeι ⁻¹ᵁ V))) a = _
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
  simp only [RingHom.mem_ker, hfac]
  constructor
  · intro ha
    exact hSubschemeIdentity (ha.trans (map_zero _).symm)
  · intro ha
    exact (congrArg _ ha).trans (map_zero _)

private theorem basicOpenEqIdeal {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) (s f : Γ(X, U.1)) (hf : f ∈ nonZeroDivisors Γ(X, U.1))
    (hJImpl : J.ideal U = Ideal.span {f}) :
    ∃ f' : Γ(X, X.basicOpen s), f' ∈ nonZeroDivisors Γ(X, X.basicOpen s) ∧
      J.ideal ⟨X.basicOpen s, U.2.basicOpen s⟩ = Ideal.span {f'} := by
  have hmapImpl := J.map_ideal_basicOpen U s
  rw [hJImpl, Ideal.map_span, Set.image_singleton] at hmapImpl
  have := U.2.isLocalization_basicOpen s
  refine ⟨_, ?_, hmapImpl.symm⟩
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) Γ(X, X.basicOpen s) hf

private theorem valueEqZero_1357 {Y : Scheme.{u}} (V : Y.Opens) (hV : V = ⊥) :
    (1 : Γ(Y, V)) = 0 := by
  have := subsingletonPresheaf V hV
  exact Subsingleton.elim _ _

theorem isLocallyGeneratedByNonZeroDivisor_openSubschemeKer {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme))
    (hZImpl : IsLocallyGeneratedByNonZeroDivisor Z) : IsLocallyGeneratedByNonZeroDivisor (openSubschemeKer Z W) := by
  have hTopologyIdentity : Topology.IsInducing ⇑(Scheme.Opens.ι W).base :=
    (Scheme.Opens.ι W).isEmbedding.toIsInducing
  have hrangeW : Set.range ⇑(Scheme.Opens.ι W).base = (W : Set Z.subscheme) := by
    rw [Scheme.Opens.range_ι]
  have hQuasiCompactEqBy_3 : QuasiCompact (Scheme.Opens.ι W) := by
    refine ⟨fun U _ hUc => ?_⟩
    refine hTopologyIdentity.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, hrangeW]
    exact hUc.inter_right hW
  have hqc : QuasiCompact (Scheme.Opens.ι W ≫ Z.subschemeι) := inferInstance
  have hpiece : ∀ V : X.affineOpens, (Z.subschemeι ⁻¹ᵁ V.1) ≤ W →
      (openSubschemeKer Z W).ideal V = Z.ideal V := by
    intro V hVW
    have h2 : RingHom.ker (CommRingCat.Hom.hom (Z.subschemeι.app V.1)) = Z.ideal V := by
      rw [← AlgebraicGeometry.Scheme.Hom.ker_apply Z.subschemeι V,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [openSubschemeKer_eq_ker, AlgebraicGeometry.Scheme.Hom.ker_apply, ringHomIdentity_12 Z W V.1 hVW, h2]
  have hAffineOpens : ∀ V : X.affineOpens,
      ((Scheme.Opens.ι W ≫ Z.subschemeι) ⁻¹ᵁ V.1) = ⊥ → (openSubschemeKer Z W).ideal V = ⊤ := by
    intro V hbot
    rw [openSubschemeKer_eq_ker, AlgebraicGeometry.Scheme.Hom.ker_apply, Ideal.eq_top_iff_one,
      RingHom.mem_ker, map_one]
    exact valueEqZero_1357 _ hbot
  intro x
  by_cases hx : x ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  · obtain ⟨N, hxNImpl, hNle⟩ := subschemeLeW Z W x hx
    obtain ⟨U₁, f₁, hHnoneHsome, hf₁, hExistsEtaleChart⟩ := hZImpl x
    have hU₁ : IsAffineOpen U₁.1 := U₁.2
    obtain ⟨s, hsN, hxs⟩ := hU₁.exists_basicOpen_le (⟨x, hxNImpl⟩ : ↥N) hHnoneHsome
    obtain ⟨f, hf, hZU⟩ := basicOpenEqIdeal Z U₁ s f₁ hf₁ hExistsEtaleChart
    have hVW : (Z.subschemeι ⁻¹ᵁ (X.basicOpen s)) ≤ W := fun v hvImpl => hNle (hsN hvImpl)
    refine ⟨⟨X.basicOpen s, hU₁.basicOpen s⟩, f, hxs, hf, ?_⟩
    exact (hpiece ⟨X.basicOpen s, hU₁.basicOpen s⟩ hVW).trans hZU
  · obtain ⟨N, hxNImpl, hExistsOpensNotMemImage⟩ := exists_opens_notMem_image Z W hW x hx
    obtain ⟨U₀, hBoundaryGet⟩ : ∃ U₀ : X.affineOpens, x ∈ U₀.1 := by
      have hx' : x ∈ (⊤ : X.Opens) := Set.mem_univ x
      rw [← iSup_affineOpens_eq_top X] at hx'
      obtain ⟨U₀, hU₀⟩ := Opens.mem_iSup.mp hx'
      exact ⟨U₀, hU₀⟩
    have hU₀ : IsAffineOpen U₀.1 := U₀.2
    obtain ⟨s, hsN, hxs⟩ := hU₀.exists_basicOpen_le (⟨x, hxNImpl⟩ : ↥N) hBoundaryGet
    refine ⟨⟨X.basicOpen s, hU₀.basicOpen s⟩, 1, hxs, one_mem _, ?_⟩
    have hbot : (Scheme.Opens.ι W ≫ Z.subschemeι) ⁻¹ᵁ (X.basicOpen s) = ⊥ := by
      refine le_antisymm ?_ bot_le
      intro w hw
      have hw2Impl : Z.subschemeι.base ((Scheme.Opens.ι W).base w) ∈ X.basicOpen s := hw
      have hmem : (Scheme.Opens.ι W).base w ∈ (W : Set Z.subscheme) := by
        rw [← Scheme.Opens.range_ι W]
        exact ⟨w, rfl⟩
      exact absurd (hsN hw2Impl) (hExistsOpensNotMemImage _ hmem)
    rw [Ideal.span_singleton_one]
    exact hAffineOpens ⟨X.basicOpen s, hU₀.basicOpen s⟩ hbot

theorem isClosedSubscheme_2 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : Z.subscheme.Opens) (hW : IsClosed (W : Set Z.subscheme)) :
    IsClosed (⇑Z.subschemeι.base '' (W : Set Z.subscheme)) :=
  Z.subschemeι.isClosedEmbedding.isClosedMap _ hW

def irreducibleComponentsInProof {Y : Scheme.{u}} (S : Set ↥Y) : Set ↥Y :=
  ⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ T ⊆ S}

theorem irreducibleComponentsIff_2 {Y : Scheme.{u}} (S : Set ↥Y) (y : ↥Y) :
    y ∈ irreducibleComponentsInProof S ↔ ∃ T ∈ irreducibleComponents ↥Y, y ∈ T ∧ T ⊆ S := by
  constructor
  · rintro ⟨T, ⟨hT, hTS⟩, hy⟩
    exact ⟨T, hT, hy, hTS⟩
  · rintro ⟨T, hT, hy, hTS⟩
    exact ⟨T, ⟨hT, hTS⟩, hy⟩

def baseInProof_21 {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) : Set ↥Y :=
  irreducibleComponentsInProof (⇑f.base ⁻¹' S)

theorem baseEqIrreducibleComponents {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) :
    baseInProof_21 f S = ⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ ⇑f.base '' T ⊆ S} := by
  unfold baseInProof_21 irreducibleComponentsInProof
  apply congrArg Set.sUnion
  ext T
  simp only [Set.mem_ofPred_eq, Set.image_subset_iff]

theorem baseIffIrreducibleComponents {Y X : Scheme.{u}} (f : Y ⟶ X) (S : Set ↥X) (y : ↥Y) :
    y ∈ baseInProof_21 f S ↔
      ∃ T ∈ irreducibleComponents ↥Y, y ∈ T ∧ ⇑f.base '' T ⊆ S := by
  rw [baseEqIrreducibleComponents]
  constructor
  · rintro ⟨T, ⟨hT, hTS⟩, hy⟩
    exact ⟨T, hT, hy, hTS⟩
  · rintro ⟨T, hT, hy, hTS⟩
    exact ⟨T, ⟨hT, hTS⟩, hy⟩

private theorem irreducibleComponentInclusion
    {Y : Scheme.{u}} (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T)
    {T' : Set ↥Y} (hT' : T' ∈ irreducibleComponents ↥Y) {y z : ↥Y}
    (hz : z ∈ irreducibleComponent y) (hZMembership_3 : z ∈ T') :
    irreducibleComponent y ⊆ T' := by
  have hCopen : IsOpen (irreducibleComponent y) :=
    hY _ (irreducibleComponent_mem_irreducibleComponents y)
  have hCclosed : IsClosed (irreducibleComponent y) := isClosed_irreducibleComponent
  have hsub : T' ⊆ irreducibleComponent y := by
    by_contra hcon
    obtain ⟨w, hSubringIdentityIdentity_2, hwCImpl⟩ := Set.not_subset.mp hcon
    obtain ⟨v, -, hv1, hv2Impl⟩ := hT'.1.2 (irreducibleComponent y) (irreducibleComponent y)ᶜ
      hCopen hCclosed.isOpen_compl ⟨z, hZMembership_3, hz⟩ ⟨w, hSubringIdentityIdentity_2, hwCImpl⟩
    exact hv2Impl hv1
  exact hT'.2 isIrreducible_irreducibleComponent hsub

theorem isClopenInProof_2 {Y : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (S : Set ↥Y) :
    IsClopen (irreducibleComponentsInProof S) := by
  have hopen : IsOpen (irreducibleComponentsInProof S) := by
    show IsOpen (⋃₀ {T | T ∈ irreducibleComponents ↥Y ∧ T ⊆ S})
    exact isOpen_sUnion fun T hT => hY T hT.1
  have hclosed : IsClosed (irreducibleComponentsInProof S) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨irreducibleComponent y, ?_, hY _ (irreducibleComponent_mem_irreducibleComponents y),
      mem_irreducibleComponent⟩
    intro z hz hCoeffMemS
    obtain ⟨T', hT', hZMembership_3, hTS⟩ := (irreducibleComponentsIff_2 S z).mp hCoeffMemS
    exact hy ((irreducibleComponentsIff_2 S y).mpr
      ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y,
        mem_irreducibleComponent,
        fun a ha => hTS (irreducibleComponentInclusion hY hT' hz hZMembership_3 ha)⟩)
  constructor <;> assumption

theorem isOpenInProof_23 {Y : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (S : Set ↥Y) :
    IsOpen (irreducibleComponentsInProof S) :=
  (isClopenInProof_2 hY S).isOpen

theorem isClopenBase {Y X : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (f : Y ⟶ X) (S : Set ↥X) :
    IsClopen (baseInProof_21 f S) :=
  isClopenInProof_2 hY _

theorem isOpenBase {Y X : Scheme.{u}}
    (hY : ∀ T ∈ irreducibleComponents ↥Y, IsOpen T) (f : Y ⟶ X) (S : Set ↥X) :
    IsOpen (baseInProof_21 f S) :=
  (isClopenBase hY f S).isOpen

private theorem sSubsetG {Y : Scheme.{u}} (x : ↥Y)
    (hdom : IsDomain (Y.presheaf.stalk x)) :
    ∃ G : Set ↥Y, IsIrreducible G ∧ x ∈ G ∧
      ∀ S : Set ↥Y, IsIrreducible S → x ∈ S → S ⊆ G := by
  have := hdom
  have : IrreducibleSpace ↥(Spec (Y.presheaf.stalk x)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Y.presheaf.stalk x)))
  have hcont : Continuous ⇑(Y.fromSpecStalk x).base := (Y.fromSpecStalk x).continuous
  have hrange : Set.range ⇑(Y.fromSpecStalk x).base = {y : ↥Y | y ⤳ x} :=
    Scheme.range_fromSpecStalk (X := Y) (x := x)
  have hirr : IsIrreducible (Set.range ⇑(Y.fromSpecStalk x).base) := by
    have h1 : IsIrreducible (⇑(Y.fromSpecStalk x).base ''
        (Set.univ : Set ↥(Spec (Y.presheaf.stalk x)))) :=
      (IrreducibleSpace.isIrreducible_univ ↥(Spec (Y.presheaf.stalk x))).image _
        hcont.continuousOn
    rwa [Set.image_univ] at h1
  refine ⟨closure (Set.range ⇑(Y.fromSpecStalk x).base), hirr.closure, ?_, ?_⟩
  · refine subset_closure ?_
    rw [hrange]
    exact specializes_rfl
  · intro S hS hxS
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hS.closure isClosed_closure
    have hAevalIffEval : closure ({ξ} : Set ↥Y) = closure S := hξ
    have hxcl : x ∈ closure ({ξ} : Set ↥Y) := by
      rw [hAevalIffEval]
      exact subset_closure hxS
    have hNNRealIdentity_5 : ξ ∈ Set.range ⇑(Y.fromSpecStalk x).base := by
      rw [hrange]
      exact specializes_iff_mem_closure.mpr hxcl
    have h2 : closure ({ξ} : Set ↥Y) ⊆ closure (Set.range ⇑(Y.fromSpecStalk x).base) :=
      closure_mono (Set.singleton_subset_iff.mpr hNNRealIdentity_5)
    intro z hz
    apply h2
    rw [hAevalIffEval]
    exact subset_closure hz

private theorem isOpenMemIsIrreducible_3 {α : Type u} [TopologicalSpace α] [NoetherianSpace α]
    (a : α) :
    ∃ W : Set α, IsOpen W ∧ a ∈ W ∧
      ∀ b ∈ W, ∃ C : Set α, IsIrreducible C ∧ a ∈ C ∧ b ∈ C := by
  have hfin : {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}.Finite :=
    Set.Finite.subset NoetherianSpace.finite_irreducibleComponents (fun C hC => hC.1)
  have hclImpl : IsClosed (⋃ C ∈ {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}, C) :=
    hfin.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)
  refine ⟨(⋃ C ∈ {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}, C)ᶜ,
    hclImpl.isOpen_compl, ?_, ?_⟩
  · intro hmem
    obtain ⟨C, hC, matrixIdentity_56⟩ := Set.mem_iUnion₂.mp hmem
    exact hC.2 matrixIdentity_56
  · intro b hb
    refine ⟨irreducibleComponent b, isIrreducible_irreducibleComponent, ?_,
      mem_irreducibleComponent⟩
    by_contra hnot
    exact hb (Set.mem_iUnion₂.mpr ⟨irreducibleComponent b,
      ⟨irreducibleComponent_mem_irreducibleComponents b, hnot⟩, mem_irreducibleComponent⟩)

theorem isOpenInProof_15 {Y : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (T : Set ↥Y) (hT : T ∈ irreducibleComponents ↥Y) : IsOpen T := by
  rw [isOpen_iff_forall_mem_open]
  intro x hxTImpl
  obtain ⟨G, hSubscheme_7, hSubalgebraEqLeTrans, hSubscheme_9⟩ :=
    sSubsetG x (isDomain_stalk_of_smooth p x)
  have hGT : G ⊆ T := hT.2 hSubscheme_7 (hSubscheme_9 T hT.1 hxTImpl)
  obtain ⟨U, hxU⟩ : ∃ U : Y.affineOpens, x ∈ U.1 := by
    have hx' : x ∈ (⊤ : Y.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top Y] at hx'
    obtain ⟨U₀, hU₀⟩ := Opens.mem_iSup.mp hx'
    exact ⟨U₀, hU₀⟩
  have : IsNoetherianRing (Y.presheaf.obj (Opposite.op (U.1 : Y.Opens))) :=
    IsLocallyNoetherian.component_noetherian U
  have hns : NoetherianSpace (U.1 : Set ↥Y) :=
    AlgebraicGeometry.noetherianSpace_of_isAffineOpen U.1 U.2
  have hxUImpl : x ∈ (U.1 : Set ↥Y) := hxU
  obtain ⟨W, hWopen, hxW, hHWopenHxU⟩ := isOpenMemIsIrreducible_3 (⟨x, hxUImpl⟩ : ↥(U.1 : Set ↥Y))
  have hUopen : IsOpen (U.1 : Set ↥Y) := U.1.2
  refine ⟨(Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' W, ?_,
    hUopen.isOpenMap_subtype_val W hWopen, ⟨⟨x, hxUImpl⟩, hxW, rfl⟩⟩
  rintro y ⟨y', hy', rfl⟩
  obtain ⟨C, hCirr, hxC, hyCImpl⟩ := hHWopenHxU y' hy'
  have himgImpl : IsIrreducible ((Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' C) :=
    hCirr.image _ continuous_subtype_val.continuousOn
  have hxim : x ∈ (Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' C := ⟨⟨x, hxUImpl⟩, hxC, rfl⟩
  exact hGT (hSubscheme_9 _ himgImpl hxim ⟨y', hyCImpl, rfl⟩)

theorem isClopenBase_2 {Y X : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (S : Set ↥X) : IsClopen (baseInProof_21 f S) :=
  isClopenBase (fun T hT => isOpenInProof_15 p T hT) f S

theorem isOpenBase_2 {Y X : Scheme.{u}} {k : Type u} [Field k]
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (S : Set ↥X) : IsOpen (baseInProof_21 f S) :=
  (isClopenBase_2 p f S).isOpen

private theorem nonZeroDivisorsMembership_6 {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) {f : R} (hf : f ∈ nonZeroDivisors R) :
    φ f ∈ nonZeroDivisors S := by
  have hfR : ∀ z : R, z * f = 0 → z = 0 := (mem_nonZeroDivisors_iff.mp hf).2
  have main : ∀ y : S, y * φ f = 0 → y = 0 := by
    intro y hy
    obtain ⟨z, rfl⟩ := hφ.2 y
    have h0 : φ (z * f) = φ 0 := by
      rw [map_mul, hy, map_zero]
    have h1 : z * f = 0 := hφ.1 h0
    rw [hfR z h1, map_zero]
  have main' : ∀ y : S, φ f * y = 0 → y = 0 := by
    intro y hy
    refine main y ?_
    rw [mul_comm]
    exact hy
  exact mem_nonZeroDivisors_iff.mpr ⟨main', main⟩

private theorem homOfLEEqScheme {X : Scheme.{u}} (V A : X.Opens) (hstrictImpl : A ≤ V) :
    X.homOfLE hstrictImpl ''ᵁ (⊤ : A.toScheme.Opens) = Scheme.Opens.ι V ⁻¹ᵁ A := by
  have hmor : X.homOfLE hstrictImpl ≫ Scheme.Opens.ι V = Scheme.Opens.ι A := by simp
  have hptImpl : ∀ w : A.toScheme, (Scheme.Opens.ι V).base ((X.homOfLE hstrictImpl).base w)
      = (Scheme.Opens.ι A).base w := by
    intro w
    have h := congrArg (fun m : A.toScheme ⟶ X => ⇑m.base w) hmor
    exact h
  have hcomp : ⇑(Scheme.Opens.ι V).base ∘ ⇑(X.homOfLE hstrictImpl).base
      = ⇑(Scheme.Opens.ι A).base := funext hptImpl
  have hinj : Function.Injective ⇑(Scheme.Opens.ι V).base :=
    (Scheme.Opens.ι V).isEmbedding.injective
  refine le_antisymm ?_ ?_
  · rintro z ⟨w, -, rfl⟩
    have hmem : (Scheme.Opens.ι A).base w ∈ (A : Set X) := by
      rw [← Scheme.Opens.range_ι A]
      exact Set.mem_range_self w
    rw [← hptImpl w] at hmem
    exact hmem
  · intro z hz
    have hrange : ⇑(Scheme.Opens.ι V).base '' Set.range ⇑(X.homOfLE hstrictImpl).base = (A : Set X) := by
      rw [← Set.range_comp, hcomp, Scheme.Opens.range_ι]
    have hzAImpl : (Scheme.Opens.ι V).base z ∈ (A : Set X) := hz
    rw [← hrange] at hzAImpl
    obtain ⟨z', ⟨w, hw⟩, hzzImpl⟩ := hzAImpl
    refine ⟨w, trivial, ?_⟩
    refine hinj ?_
    exact (congrArg (⇑(Scheme.Opens.ι V).base) hw).trans hzzImpl

private theorem isAffineOpenScheme {X : Scheme.{u}} (V A : X.Opens)
    (hA : IsAffineOpen A) (hstrictImpl : A ≤ V) :
    IsAffineOpen (Scheme.Opens.ι V ⁻¹ᵁ A) := by
  have : IsAffine A.toScheme := hA
  have htop : IsAffineOpen (⊤ : A.toScheme.Opens) := by apply isAffineOpen_top
  have h1 : IsAffineOpen (X.homOfLE hstrictImpl ''ᵁ (⊤ : A.toScheme.Opens)) :=
    htop.image_of_isOpenImmersion (X.homOfLE hstrictImpl)
  rwa [homOfLEEqScheme V A hstrictImpl] at h1

private theorem comapEqIdeal_7 {X : Scheme.{u}} (K : X.IdealSheafData) (V : X.Opens)
    (P : V.toScheme.affineOpens) (O : X.Opens) (hO : IsAffineOpen O)
    (e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ O) (hSchemeEqO : Scheme.Opens.ι V ''ᵁ P.1 = O) :
    (K.comap (Scheme.Opens.ι V)).ideal P =
      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V) O P.1 e))
        (K.ideal ⟨O, hO⟩) := by
  subst hSchemeEqO
  have : QuasiCompact (K.subschemeι ∣_ V) := inferInstance
  have h1 : K.ideal ⟨Scheme.Opens.ι V ''ᵁ P.1, hO⟩
      = RingHom.ker (CommRingCat.Hom.hom (K.subschemeι.app (Scheme.Opens.ι V ''ᵁ P.1))) := by
    rw [← AlgebraicGeometry.Scheme.Hom.ker_apply K.subschemeι
        ⟨Scheme.Opens.ι V ''ᵁ P.1, hO⟩, Scheme.IdealSheafData.ker_subschemeι]
  rw [comapEqSubscheme K V,
    AlgebraicGeometry.Scheme.Hom.ker_apply (K.subschemeι ∣_ V) P,
    ringHomEqIdeal_4 K.subschemeι V P e, h1]

private theorem isLocallyGeneratedByNonZeroDivisor_6 {X : Scheme.{u}} (K : X.IdealSheafData)
    (hK : IsLocallyGeneratedByNonZeroDivisor K) (V : X.Opens) :
    IsLocallyGeneratedByNonZeroDivisor (K.comap (Scheme.Opens.ι V)) := by
  intro x
  obtain ⟨Q, hxQ⟩ : ∃ Q : V.toScheme.affineOpens, x ∈ Q.1 := by
    have hx' : x ∈ (⊤ : V.toScheme.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top V.toScheme] at hx'
    obtain ⟨Q, hQ⟩ := Opens.mem_iSup.mp hx'
    exact ⟨Q, hQ⟩
  obtain ⟨U₁, f₁, hExistsIsAffineOpenMemAndSubset, hf₁, hSchemeOpens⟩ := hK ((Scheme.Opens.ι V).base x)
  have hSchemeIdentity_2 : (Scheme.Opens.ι V).base x ∈ Scheme.Opens.ι V ''ᵁ Q.1 := ⟨x, hxQ, rfl⟩
  obtain ⟨s, hExistsBasicOpenLe, hysImpl⟩ := U₁.2.exists_basicOpen_le
    (⟨(Scheme.Opens.ι V).base x, hSchemeIdentity_2⟩ : ↥(Scheme.Opens.ι V ''ᵁ Q.1)) hExistsIsAffineOpenMemAndSubset
  obtain ⟨f, hf, hSubscheme_5⟩ := basicOpenEqIdeal K U₁ s f₁ hf₁ hSchemeOpens
  have hstrictImpl : X.basicOpen s ≤ V := le_trans hExistsBasicOpenLe (Scheme.Opens.ι_image_le ..)
  have hP : IsAffineOpen (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) :=
    isAffineOpenScheme V (X.basicOpen s) (U₁.2.basicOpen s) hstrictImpl
  have hSchemeEqBasicOpen : Scheme.Opens.ι V ''ᵁ (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) = X.basicOpen s :=
    schemeEqO_2 V (X.basicOpen s) hstrictImpl
  have hbij := AlgebraicGeometry.IsOpenImmersion.bijective_appLE_of_image_eq (Scheme.Opens.ι V)
    (X.basicOpen s) (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) le_rfl hSchemeEqBasicOpen
  refine ⟨⟨Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s, hP⟩,
    (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι V) (X.basicOpen s)
      (Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s) le_rfl)) f, hysImpl, ?_, ?_⟩
  · exact nonZeroDivisorsMembership_6 _ hbij hf
  · rw [comapEqIdeal_7 K V ⟨Scheme.Opens.ι V ⁻¹ᵁ X.basicOpen s, hP⟩ (X.basicOpen s)
      (U₁.2.basicOpen s) le_rfl hSchemeEqBasicOpen, hSubscheme_5, Ideal.map_span, Set.image_singleton]

theorem isBlowupAlongIdealSheafDvdRestrict {X X' : Scheme.{u}} {π : X' ⟶ X}
    {Z : X.IdealSheafData} (h : IsBlowupAlongIdealSheaf π Z) (U : X.Opens) :
    IsBlowupAlongIdealSheaf (π ∣_ U) (restrictIdeal Z U) := by
  have hcomap : (restrictIdeal Z U).comap (π ∣_ U)
      = (Z.comap π).comap (Scheme.Opens.ι (π ⁻¹ᵁ U)) := by
    rw [restrictIdealEqComap, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  refine And.intro ?_ ?_
  · rw [hcomap]
    exact isLocallyGeneratedByNonZeroDivisor_6 (Z.comap π) h.1 (π ⁻¹ᵁ U)
  · intro W g hg
    have hg' : IsLocallyGeneratedByNonZeroDivisor (Z.comap (g ≫ Scheme.Opens.ι U)) := by
      rw [Scheme.IdealSheafData.comap_comp, ← restrictIdealEqComap]
      exact hg
    obtain ⟨t, ht, htu⟩ := h.2 W (g ≫ Scheme.Opens.ι U) hg'
    have ht' : t ≫ π = g ≫ Scheme.Opens.ι U := ht
    have hrange : Set.range ⇑t.base ⊆ Set.range ⇑(Scheme.Opens.ι (π ⁻¹ᵁ U)).base := by
      rw [Scheme.Opens.range_ι]
      rintro z ⟨w, rfl⟩
      have hr : (g ≫ Scheme.Opens.ι U).base w ∈ Set.range ⇑(Scheme.Opens.ι U).base :=
        Set.mem_range_self _
      rw [Scheme.Opens.range_ι, ← ht'] at hr
      simpa using hr
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange, ?_, ?_⟩
    · show IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange ≫ (π ∣_ U) = g
      rw [← cancel_mono (Scheme.Opens.ι U), Category.assoc, morphismRestrict_ι,
        ← Category.assoc, IsOpenImmersion.lift_fac]
      exact ht'
    · intro y hy
      have hy' : y ≫ (π ∣_ U) = g := hy
      have hytImpl : y ≫ Scheme.Opens.ι (π ⁻¹ᵁ U) = t := by
        refine htu _ ?_
        show (y ≫ Scheme.Opens.ι (π ⁻¹ᵁ U)) ≫ π = g ≫ Scheme.Opens.ι U
        rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hy']
      show y = IsOpenImmersion.lift (Scheme.Opens.ι (π ⁻¹ᵁ U)) t hrange
      rw [← cancel_mono (Scheme.Opens.ι (π ⁻¹ᵁ U)), hytImpl, IsOpenImmersion.lift_fac]

private theorem nonZeroDivisorsEqIdeal_2 {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) (hψ : Function.Bijective ψ) (t : S) (ht : t ∈ nonZeroDivisors S) :
    ∃ u : R, u ∈ nonZeroDivisors R ∧ Ideal.comap ψ (Ideal.span {t}) = Ideal.span {u} := by
  obtain ⟨u, hu⟩ := hψ.2 t
  obtain ⟨ht1Impl, ht2Impl⟩ := mem_nonZeroDivisors_iff.mp ht
  refine ⟨u, ?_, ?_⟩
  · refine mem_nonZeroDivisors_iff.mpr ⟨?_, ?_⟩
    · intro a ha
      have h' : t * ψ a = 0 := by rw [← hu, ← map_mul, ha, map_zero]
      have h'' : ψ a = 0 := ht1Impl (ψ a) h'
      apply hψ.1
      rw [h'', map_zero]
    · intro a ha
      have h' : ψ a * t = 0 := by rw [← hu, ← map_mul, ha, map_zero]
      have h'' : ψ a = 0 := ht2Impl (ψ a) h'
      apply hψ.1
      rw [h'', map_zero]
  · refine le_antisymm ?_ ?_
    · intro a ha
      rw [Ideal.mem_comap, Ideal.mem_span_singleton] at ha
      obtain ⟨c, hc⟩ := ha
      obtain ⟨c', rfl⟩ := hψ.2 c
      rw [Ideal.mem_span_singleton]
      refine ⟨c', hψ.1 ?_⟩
      rw [map_mul, hu]
      exact hc
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hu]
      exact Ideal.mem_span_singleton_self t

private theorem iso_hom_base_inv_base_applyImpl {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (x : A) :
    (inv φ).base (φ.base x) = x := by
  have h2 : (φ ≫ inv φ).base x = (𝟙 A : A ⟶ A).base x := by rw [IsIso.hom_inv_id]
  exact h2

private theorem iso_inv_base_hom_base_applyImpl {A B : Scheme.{u}} (φ : A ⟶ B) [IsIso φ] (y : B) :
    φ.base ((inv φ).base y) = y := by
  have h2 : (inv φ ≫ φ).base y = (𝟙 B : B ⟶ B).base y := by rw [IsIso.inv_hom_id]
  exact h2

private theorem isAffineOpen_3 {A Y : Scheme.{u}} (f : A ⟶ Y)
    [IsOpenImmersion f] (O : Y.Opens) (hO : IsAffineOpen O)
    (hle : O ≤ Scheme.Hom.opensRange f) : IsAffineOpen (f ⁻¹ᵁ O) := by
  have : IsOpenImmersion (Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f) := inferInstance
  have hr : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f).base
      = Set.range ⇑(Scheme.Opens.ι O).base := by
    have h1 : Set.range ⇑(Scheme.Opens.ι O).base = (O : Set Y) := Scheme.Opens.range_ι O
    have h2 : ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f).base
        = ⇑f.base ∘ ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base := rfl
    rw [h1, h2, Set.range_comp, Scheme.Opens.range_ι]
    exact Set.image_preimage_eq_of_subset (fun y hy => hle hy)
  have e := IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ O) ≫ f) (Scheme.Opens.ι O) hr
  have : IsAffine O.toScheme := hO
  have : IsOpenImmersion (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O)) := inferInstance
  have himgImpl : (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O)) ''ᵁ (⊤ : O.toScheme.Opens) = f ⁻¹ᵁ O := by
    refine le_antisymm ?_ ?_
    · rintro z ⟨y, -, rfl⟩
      have h3 : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base = ((f ⁻¹ᵁ O) : Set A) :=
        Scheme.Opens.range_ι (f ⁻¹ᵁ O)
      have h4 : (Scheme.Opens.ι (f ⁻¹ᵁ O)).base ((inv e.hom).base y)
          ∈ Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ O)).base := ⟨(inv e.hom).base y, rfl⟩
      rw [h3] at h4
      exact h4
    · intro z hz
      refine ⟨e.hom.base (⟨z, hz⟩ : ↥(f ⁻¹ᵁ O)), trivial, ?_⟩
      exact congrArg (fun w : ↥(f ⁻¹ᵁ O) => (w : ↥A))
        (iso_hom_base_inv_base_applyImpl e.hom (⟨z, hz⟩ : ↥(f ⁻¹ᵁ O)))
  have htop : IsAffineOpen (⊤ : O.toScheme.Opens) := isAffineOpen_top _
  have hres := htop.image_of_isOpenImmersion (inv e.hom ≫ Scheme.Opens.ι (f ⁻¹ᵁ O))
  rwa [himgImpl] at hres

private theorem comapEqSubscheme_2 {A B : Scheme.{u}} (K : B.IdealSheafData) (φ : A ⟶ B)
    [IsIso φ] : K.comap φ = (K.subschemeι ≫ inv φ).ker := by
  have hcondImpl : (K.subschemeι ≫ inv φ) ≫ φ = 𝟙 K.subscheme ≫ K.subschemeι := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  have hfst := Limits.pullback.lift_fst (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) hcondImpl
  have hsnd := Limits.pullback.lift_snd (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) hcondImpl
  have : IsIso (Limits.pullback.lift (K.subschemeι ≫ inv φ) (𝟙 K.subscheme) hcondImpl) := by
    refine ⟨⟨Limits.pullback.snd φ K.subschemeι, hsnd, ?_⟩⟩
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hfst, ← Category.assoc, ← Limits.pullback.condition,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hsnd, Category.comp_id, Category.id_comp]
  rw [comapEqLimits φ K, ← hfst, Scheme.Hom.ker_comp_of_isIso]

private theorem comapEqIdeal_5 {A B : Scheme.{u}} (K : B.IdealSheafData) (φ : A ⟶ B)
    [IsIso φ] (P : A.affineOpens) (Q : B.Opens) (hQaff : IsAffineOpen Q)
    (hleInProof : Q ≤ inv φ ⁻¹ᵁ P.1) (hQ : inv φ ⁻¹ᵁ P.1 = Q) :
    (K.comap φ).ideal P
      = Ideal.comap (CommRingCat.Hom.hom (Scheme.Hom.appLE (inv φ) P.1 Q hleInProof))
          (K.ideal ⟨Q, hQaff⟩) := by
  subst hQ
  have : QuasiCompact (K.subschemeι ≫ inv φ) := inferInstance
  have happ : Scheme.Hom.appLE (inv φ) P.1 (inv φ ⁻¹ᵁ P.1) hleInProof = (inv φ).app P.1 :=
    (Scheme.Hom.app_eq_appLE (inv φ)).symm
  have hfac : ∀ a, (CommRingCat.Hom.hom ((K.subschemeι ≫ inv φ).app P.1)) a
      = (CommRingCat.Hom.hom (K.subschemeι.app (inv φ ⁻¹ᵁ P.1)))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (inv φ) P.1 (inv φ ⁻¹ᵁ P.1) hleInProof)) a) := by
    intro a
    rw [happ]
    show (CommRingCat.Hom.hom ((inv φ).app P.1 ≫ K.subschemeι.app (inv φ ⁻¹ᵁ P.1))) a = _
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
  have hIdealHQaff : K.ideal ⟨inv φ ⁻¹ᵁ P.1, hQaff⟩
      = RingHom.ker (CommRingCat.Hom.hom (K.subschemeι.app (inv φ ⁻¹ᵁ P.1))) := by
    rw [← AlgebraicGeometry.Scheme.Hom.ker_apply K.subschemeι ⟨inv φ ⁻¹ᵁ P.1, hQaff⟩,
      Scheme.IdealSheafData.ker_subschemeι]
  rw [comapEqSubscheme_2 K φ,
    AlgebraicGeometry.Scheme.Hom.ker_apply (K.subschemeι ≫ inv φ) P, hIdealHQaff]
  refine Ideal.ext fun a => ?_
  constructor
  · intro ha
    refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    rw [← hfac a]
    exact RingHom.mem_ker.mp ha
  · intro ha
    refine RingHom.mem_ker.mpr ?_
    rw [hfac a]
    exact RingHom.mem_ker.mp (Ideal.mem_comap.mp ha)

private theorem isLocallyGeneratedByNonZeroDivisor_8 {A B : Scheme.{u}} (K : B.IdealSheafData)
    (hK : IsLocallyGeneratedByNonZeroDivisor K) (φ : A ⟶ B) [IsIso φ] :
    IsLocallyGeneratedByNonZeroDivisor (K.comap φ) := by
  intro x
  obtain ⟨O, t, hxO, ht, eReal_11⟩ := hK (φ.base x)
  have hsurj : O.1 ≤ Scheme.Hom.opensRange φ := by
    intro y _
    exact ⟨(inv φ).base y, iso_inv_base_hom_base_applyImpl φ y⟩
  have hPaff : IsAffineOpen (φ ⁻¹ᵁ O.1) :=
    isAffineOpen_3 φ O.1 O.2 hsurj
  have hpre : inv φ ⁻¹ᵁ (φ ⁻¹ᵁ O.1) = O.1 := by
    refine le_antisymm ?_ ?_
    · intro y hy
      have hy' : φ.base ((inv φ).base y) ∈ O.1 := hy
      rwa [iso_inv_base_hom_base_applyImpl φ y] at hy'
    · intro y hy
      show φ.base ((inv φ).base y) ∈ O.1
      rw [iso_inv_base_hom_base_applyImpl φ y]
      exact hy
  have himgImpl : inv φ ''ᵁ O.1 = φ ⁻¹ᵁ O.1 := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨z, hz, rfl⟩
      show φ.base ((inv φ).base z) ∈ O.1
      rw [iso_inv_base_hom_base_applyImpl φ z]
      exact hz
    · intro y hy
      exact ⟨φ.base y, hy, iso_hom_base_inv_base_applyImpl φ y⟩
  have : IsOpenImmersion (inv φ) := inferInstance
  have hbij := AlgebraicGeometry.IsOpenImmersion.bijective_appLE_of_image_eq (inv φ)
    (φ ⁻¹ᵁ O.1) O.1 hpre.ge himgImpl
  obtain ⟨u, hu, hspanImpl⟩ := nonZeroDivisorsEqIdeal_2
    (CommRingCat.Hom.hom (Scheme.Hom.appLE (inv φ) (φ ⁻¹ᵁ O.1) O.1 hpre.ge)) hbij t ht
  refine ⟨⟨φ ⁻¹ᵁ O.1, hPaff⟩, u, hxO, hu, ?_⟩
  rw [comapEqIdeal_5 K φ ⟨φ ⁻¹ᵁ O.1, hPaff⟩ O.1 O.2 hpre.ge hpre, eReal_11, hspanImpl]

private theorem isLocallyGeneratedByNonZeroDivisor_10 {A Y : Scheme.{u}}
    (K : Y.IdealSheafData) (hK : IsLocallyGeneratedByNonZeroDivisor K) (f : A ⟶ Y) [IsOpenImmersion f] :
    IsLocallyGeneratedByNonZeroDivisor (K.comap f) := by
  have h1 : (K.comap (Scheme.Opens.ι f.opensRange)).comap f.isoOpensRange.hom = K.comap f := by
    rw [← Scheme.IdealSheafData.comap_comp, f.isoOpensRange_hom_ι]
  rw [← h1]
  exact isLocallyGeneratedByNonZeroDivisor_8 (K.comap (Scheme.Opens.ι f.opensRange))
    (isLocallyGeneratedByNonZeroDivisor_6 K hK f.opensRange) f.isoOpensRange.hom

theorem isBlowupAlongIdealSheafLimits_2 {X X' V : Scheme.{u}} {π : X' ⟶ X}
    {Z : X.IdealSheafData} (h : IsBlowupAlongIdealSheaf π Z) (j : V ⟶ X) [IsOpenImmersion j] :
    IsBlowupAlongIdealSheaf (Limits.pullback.snd π j) (Z.comap j) := by
  obtain ⟨hcart, huniv⟩ := h
  refine ⟨?_, ?_⟩
  · have hcomp : (Z.comap j).comap (Limits.pullback.snd π j)
        = (Z.comap π).comap (Limits.pullback.fst π j) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Limits.pullback.condition]
    rw [hcomp]
    exact isLocallyGeneratedByNonZeroDivisor_10 (Z.comap π) hcart
      (Limits.pullback.fst π j)
  · intro W g hg
    have hg' : IsLocallyGeneratedByNonZeroDivisor (Z.comap (g ≫ j)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hg
    obtain ⟨m, hm, hHunivHg⟩ := huniv W (g ≫ j) hg'
    refine ⟨Limits.pullback.lift m g hm, Limits.pullback.lift_snd m g hm, ?_⟩
    intro k hk
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Limits.pullback.lift_fst]
      refine hHunivHg _ ?_
      show (k ≫ Limits.pullback.fst π j) ≫ π = g ≫ j
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hk]
    · rw [Limits.pullback.lift_snd]
      exact hk

end FunctorialResolution

end
