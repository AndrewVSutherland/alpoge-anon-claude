import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.ResolutionOfSingularities.StrictTransforms.BlowupIsoOffCenter
import R.BlowupsOfSchemes.BlowupSequences.BlowupOpenCover
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.EtaleCoordinates.OpenImmersionAppLE
import R.BlowupsOfSchemes.EmbeddedResolution.ReducedSubscheme
import R.ResolutionOfSingularities.EtaleCoordinates.SchemeMorphismProperties
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

def strictTransformOpens {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    ((D.comap π).subscheme).Opens :=
  (D.comap π).subschemeι ⁻¹ᵁ (Z.comap π).support.compl

theorem coe_strictTransformOpens {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    ((strictTransformOpens π Z D : ((D.comap π).subscheme).Opens) :
        Set ((D.comap π).subscheme)) =
      ⇑(D.comap π).subschemeι.base ⁻¹' ((Z.comap π).support.compl : Set X₁) := rfl

def strictTransformOpensToScheme {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    (strictTransformOpens π Z D).toScheme ⟶ X₁ :=
  Scheme.Opens.ι (strictTransformOpens π Z D) ≫ (D.comap π).subschemeι

theorem schemeIdentity_5 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    strictTransformOpensToScheme π Z D =
      Scheme.Opens.ι (strictTransformOpens π Z D) ≫ (D.comap π).subschemeι := rfl

theorem subschemeEq {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    comapSubschemeToScheme π Z D = strictTransformOpensToScheme π Z D := rfl

theorem strictTransformEqKer_2 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    strictTransform π Z D = (strictTransformOpensToScheme π Z D).ker := rfl

private theorem ker_ideal_eq_ker_app {W Z : Scheme.{u}} (g : W ⟶ Z) [QuasiCompact g]
    (U : Z.affineOpens) :
    (Scheme.Hom.ker g).ideal U = RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := by
  simp

private theorem range_comp_base {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range ⇑(f ≫ g) = ⇑g '' Set.range ⇑f := by
  ext x
  simp [Set.range_comp]

private theorem ker_le_ker_of_comp_eq {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (e : A ⟶ B)
    (h : e ≫ g = f) : g.ker ≤ f.ker := by
  subst h; exact Scheme.Hom.le_ker_comp e g

theorem ker_eq_ker_of_isIso_comp {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (e : A ⟶ B)
    [IsIso e] (h : e ≫ g = f) : f.ker = g.ker := by
  subst h; exact Scheme.Hom.ker_comp_of_isIso e g

private theorem schemeEqO {X : Scheme.{u}} (U O : X.Opens) (h : O ≤ U) :
    Scheme.Opens.ι U ''ᵁ (Scheme.Opens.ι U ⁻¹ᵁ O) = O := by
  refine le_antisymm ?_ ?_
  · rintro x ⟨y, hy, rfl⟩
    exact hy
  · intro x hx
    exact ⟨⟨x, h hx⟩, hx, rfl⟩

theorem schemeIdentity_4 {W T : Scheme.{u}} (m : W ⟶ T) [QuasiCompact m]
    (V : T.Opens) :
    (Scheme.Hom.ker m).comap (Scheme.Opens.ι V) = Scheme.Hom.ker (m ∣_ V) := by
  refine Scheme.IdealSheafData.ext ?_
  funext P
  have hQaff : IsAffineOpen (Scheme.Opens.ι V ''ᵁ P.1) :=
    P.2.image_of_isOpenImmersion (Scheme.Opens.ι V)
  have hpre : Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) = P.1 :=
    (Scheme.Opens.ι V).preimage_image_eq P.1
  have e : P.1 ≤ Scheme.Opens.ι V ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) := hpre.ge
  have hpre2 : ((m ∣_ V) ⁻¹ᵁ P.1)
      = Scheme.Opens.ι (m ⁻¹ᵁ V) ⁻¹ᵁ (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) := by
    rw [← Scheme.Hom.comp_preimage, ← morphismRestrict_ι, Scheme.Hom.comp_preimage, hpre]
  have hQV : (Scheme.Opens.ι V ''ᵁ P.1) ≤ V := Scheme.Opens.ι_image_le V P.1
  have hle : m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) ≤ m ⁻¹ᵁ V := fun x hx => hQV hx
  have himgImpl : Scheme.Opens.ι (m ⁻¹ᵁ V) ''ᵁ ((m ∣_ V) ⁻¹ᵁ P.1)
      = m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1) := by
    rw [hpre2]
    exact schemeEqO (m ⁻¹ᵁ V) (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) hle
  have hbij := IsOpenImmersion.bijective_appLE_of_image_eq (Scheme.Opens.ι V)
    (Scheme.Opens.ι V ''ᵁ P.1) P.1 e rfl
  have hinj := (IsOpenImmersion.bijective_appLE_of_image_eq (Scheme.Opens.ι (m ⁻¹ᵁ V))
    (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) hpre2.le himgImpl).1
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
    exact Scheme.Hom.appLE_congr_hom (morphismRestrict_ι m V) ..
  have hsqrImpl : ∀ x, (CommRingCat.Hom.hom ((m ∣_ V).app P.1))
        ((CommRingCat.Hom.hom
          (Scheme.Hom.appLE (Scheme.Opens.ι V) (Scheme.Opens.ι V ''ᵁ P.1) P.1 e)) x)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι (m ⁻¹ᵁ V))
          (m ⁻¹ᵁ (Scheme.Opens.ι V ''ᵁ P.1)) ((m ∣_ V) ⁻¹ᵁ P.1) hpre2.le))
        ((CommRingCat.Hom.hom (m.app (Scheme.Opens.ι V ''ᵁ P.1))) x) := by
    intro x
    have h' := congrArg (fun mm => (CommRingCat.Hom.hom mm) x) hsq
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h'
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ (Scheme.Opens.ι V)
      ⟨Scheme.Opens.ι V ''ᵁ P.1, hQaff⟩ P e,
    ker_ideal_eq_ker_app m ⟨Scheme.Opens.ι V ''ᵁ P.1, hQaff⟩, ker_ideal_eq_ker_app (m ∣_ V) P]
  dsimp only
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, hsqrImpl x]
    rw [RingHom.mem_ker] at hx
    rw [hx, map_zero]
  · intro y hy
    rw [RingHom.mem_ker] at hy
    obtain ⟨x, rfl⟩ := hbij.2 y
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker]
    apply hinj
    rw [← hsqrImpl x, hy, map_zero]

theorem schemeIdentity_9 {W T S : Scheme.{u}} (m : W ⟶ T) [QuasiCompact m]
    (V : T.Opens) (n : S ⟶ V.toScheme) (e : S ⟶ (m ⁻¹ᵁ V).toScheme) [IsIso e]
    (h : e ≫ (m ∣_ V) = n) :
    (Scheme.Hom.ker m).comap (Scheme.Opens.ι V) = Scheme.Hom.ker n := by
  rw [schemeIdentity_4 m V, ker_eq_ker_of_isIso_comp n (m ∣_ V) e h]

theorem support_strictTransform_eq_closure_preimage {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (strictTransformOpensToScheme π Z D)] :
    ((strictTransform π Z D).support : Set X₁) =
      closure (⇑π.base ⁻¹' ((D.support : Set X) \ (Z.support : Set X))) := by
  have h1 : (((Z.comap π).support.compl : X₁.Opens) : Set X₁) =
      (⇑π.base ⁻¹' (Z.support : Set X))ᶜ := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have h2 : (((D.comap π).support : Closeds X₁) : Set X₁) =
      ⇑π.base ⁻¹' (D.support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  rw [strictTransformEqKer_2, Scheme.Hom.support_ker]
  congr 1
  rw [schemeIdentity_5, range_comp_base, Scheme.Opens.range_ι,
    coe_strictTransformOpens, Set.image_preimage_eq_inter_range,
    Scheme.IdealSheafData.range_subschemeι, h1, h2]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff]
  tauto

theorem rangeEqBase {X X₁ : Scheme.{u}} (f : X₁ ⟶ X)
    (Z J : X.IdealSheafData) :
    Set.range ⇑(comapSubschemeToScheme f Z J).base =
      ⇑f.base ⁻¹' ((J.support : Set X) \ (Z.support : Set X)) := by
  have h1 : (((Z.comap f).support.compl : X₁.Opens) : Set X₁) =
      (⇑f.base ⁻¹' (Z.support : Set X))ᶜ := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have h2 : (((J.comap f).support : Closeds X₁) : Set X₁) =
      ⇑f.base ⁻¹' (J.support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hcoe : ((comapSubscheme_2 f Z J : ((J.comap f).subscheme).Opens) :
        Set ((J.comap f).subscheme))
      = ⇑(J.comap f).subschemeι.base ⁻¹' ((Z.comap f).support.compl : Set X₁) := rfl
  rw [comapSubschemeIdentity, range_comp_base, Scheme.Opens.range_ι, hcoe,
    Set.image_preimage_eq_inter_range, Scheme.IdealSheafData.range_subschemeι, h1, h2]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff]
  tauto

theorem rangeSubsetComap {X X₁ : Scheme.{u}} (f : X₁ ⟶ X)
    (Z J : X.IdealSheafData) :
    Set.range ⇑(comapSubschemeToScheme f Z J).base ⊆ (((Z.comap f).support : Set X₁))ᶜ := by
  have h2 : (((Z.comap f).support : Closeds X₁) : Set X₁) =
      ⇑f.base ⁻¹' (Z.support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  rw [rangeEqBase, h2]
  intro x hx
  exact hx.2

theorem strictTransformSubsetClosure {X X₁ : Scheme.{u}} (f : X₁ ⟶ X)
    (Z J : X.IdealSheafData) [QuasiCompact (strictTransformOpensToScheme f Z J)] :
    ((strictTransform f Z J).support : Set X₁) ⊆
      closure (Set.range ⇑(comapSubschemeToScheme f Z J).base) := by
  rw [rangeEqBase]
  exact (support_strictTransform_eq_closure_preimage f Z J).le

theorem support_strictTransform_eq_closure_sdiff {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (strictTransformOpensToScheme π Z D)] :
    ((strictTransform π Z D).support : Set X₁) =
      closure (((D.comap π).support : Set X₁) \ ((Z.comap π).support : Set X₁)) := by
  have h1 : (((Z.comap π).support : Closeds X₁) : Set X₁) =
      ⇑π.base ⁻¹' (Z.support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have h2 : (((D.comap π).support : Closeds X₁) : Set X₁) =
      ⇑π.base ⁻¹' (D.support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  rw [support_strictTransform_eq_closure_preimage π Z D, h1, h2, Set.preimage_sdiff]

theorem comap_le_strictTransform_2 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (strictTransformOpensToScheme π Z D)] :
    ((strictTransform π Z D).support : Set X₁) ⊆
      closure (((D.comap π).support : Set X₁) \ ((Z.comap π).support : Set X₁)) :=
  (support_strictTransform_eq_closure_sdiff π Z D).le

theorem rangeSubsetClosure {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (strictTransformOpensToScheme π Z D)] :
    Set.range ⇑(strictTransform π Z D).subschemeι.base ⊆
      closure (((D.comap π).support : Set X₁) \ ((Z.comap π).support : Set X₁)) := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact comap_le_strictTransform_2 π Z D

theorem comap_le_strictTransform {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    D.comap π ≤ strictTransform π Z D := by
  rw [strictTransformEqKer_2, schemeIdentity_5]
  calc D.comap π = (D.comap π).subschemeι.ker :=
        (Scheme.IdealSheafData.ker_subschemeι _).symm
    _ ≤ _ := Scheme.Hom.le_ker_comp _ _

theorem strictTransform_top {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    strictTransform f Z (⊤ : X.IdealSheafData) = ⊤ := by
  have h := comap_le_strictTransform f Z ⊤
  rw [Scheme.IdealSheafData.comap_top] at h
  exact le_antisymm le_top h

theorem subschemeEqK {A B : Scheme.{u}} (K : A.IdealSheafData) (f : A ⟶ B)
    [IsOpenImmersion f] [QuasiCompact K.subschemeι] [QuasiCompact (K.subschemeι ≫ f)] :
    (K.subschemeι ≫ f).ker.comap f = K := by
  rw [comap_ker_comp_of_isOpenImmersion, Scheme.IdealSheafData.ker_subschemeι]

private theorem subschemeEqComap_3 {T : Scheme.{u}} (K : T.IdealSheafData) (V : T.Opens) :
    (K.subschemeι ∣_ V).ker = K.comap (Scheme.Opens.ι V) := by
  have h := isPullback_morphismRestrict K.subschemeι V
  have hfac : h.isoPullback.hom ≫ Limits.pullback.fst (Scheme.Opens.ι V) K.subschemeι
      = K.subschemeι ∣_ V := h.isoPullback_hom_fst
  show (K.subschemeι ∣_ V).ker = (Limits.pullback.fst (Scheme.Opens.ι V) K.subschemeι).ker
  rw [← hfac, Scheme.Hom.ker_comp_of_isIso]

private theorem isIsoEqSubscheme {T : Scheme.{u}} (K : T.IdealSheafData) (V : T.Opens) :
    ∃ e : (K.subschemeι ⁻¹ᵁ V).toScheme ⟶ (K.comap (Scheme.Opens.ι V)).subscheme,
      IsIso e ∧ e ≫ (K.comap (Scheme.Opens.ι V)).subschemeι = K.subschemeι ∣_ V := by
  have hk : (K.subschemeι ∣_ V).ker = (K.comap (Scheme.Opens.ι V)).subschemeι.ker := by
    rw [subschemeEqComap_3, Scheme.IdealSheafData.ker_subschemeι]
  refine ⟨IsClosedImmersion.lift (K.comap (Scheme.Opens.ι V)).subschemeι
      (K.subschemeι ∣_ V) (le_of_eq hk.symm), ?_, IsClosedImmersion.lift_fac _ _ _⟩
  exact IsClosedImmersion.isIso_of_ker_eq (K.subschemeι ∣_ V)
    (K.comap (Scheme.Opens.ι V)).subschemeι _ (IsClosedImmersion.lift_fac _ _ _) hk

theorem schemeEqComap {T : Scheme.{u}} (K : T.IdealSheafData) (V : T.Opens) :
    (Scheme.Opens.ι (K.subschemeι ⁻¹ᵁ V) ≫ K.subschemeι).ker =
      ((K.comap (Scheme.Opens.ι V)).subschemeι ≫ Scheme.Opens.ι V).ker := by
  obtain ⟨e, he, hfac⟩ := isIsoEqSubscheme K V
  have := he
  rw [← morphismRestrict_ι K.subschemeι V, ← hfac, Category.assoc]
  exact Scheme.Hom.ker_comp_of_isIso e _

theorem isReduced_subscheme_strictTransform {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) (h : IsBlowupAlongIdealSheaf π Z) [IsReduced D.subscheme]
    [QuasiCompact (strictTransformOpensToScheme π Z D)] :
    IsReduced (strictTransform π Z D).subscheme := by
  have h1 := h.restrictImpl Z.support.compl
  rw [comapEqTop_2 Z] at h1
  have : IsIso (π ∣_ Z.support.compl) := h1.isIso_of_top
  have hsupp : (Z.comap π).support.compl = π ⁻¹ᵁ Z.support.compl := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hcc : (D.comap π).comap (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl))
      = (D.comap (Scheme.Opens.ι Z.support.compl)).comap (π ∣_ Z.support.compl) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  obtain ⟨e₁, he₁, -⟩ := isIsoEqSubscheme (D.comap π) (π ⁻¹ᵁ Z.support.compl)
  obtain ⟨e₂, he₂, -⟩ :=
    Scheme.IdealSheafData.exists_iso_subscheme_comap_of_isIso (π ∣_ Z.support.compl)
      (D.comap (Scheme.Opens.ι Z.support.compl))
  obtain ⟨e₃, hOneBound_34, -⟩ := isIsoEqSubscheme D Z.support.compl
  have := he₁
  have := he₂
  have := hOneBound_34
  have : IsReduced (D.subschemeι ⁻¹ᵁ Z.support.compl).toScheme :=
    isReduced_of_isOpenImmersion (Scheme.Opens.ι (D.subschemeι ⁻¹ᵁ Z.support.compl))
  have : IsReduced (D.comap (Scheme.Opens.ι Z.support.compl)).subscheme :=
    isReduced_of_isOpenImmersion (inv e₃)
  have : IsReduced
      ((D.comap (Scheme.Opens.ι Z.support.compl)).comap (π ∣_ Z.support.compl)).subscheme :=
    isReduced_of_isOpenImmersion e₂
  have : IsReduced ((D.comap π).comap (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl))).subscheme := by
    rw [hcc]; infer_instance
  have : IsReduced (strictTransformOpens π Z D).toScheme := by
    have hrw : strictTransformOpens π Z D
        = (D.comap π).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl) := by
      show (D.comap π).subschemeι ⁻¹ᵁ (Z.comap π).support.compl
          = (D.comap π).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)
      rw [hsupp]
    rw [hrw]
    exact isReduced_of_isOpenImmersion e₁
  rw [strictTransformEqKer_2]
  exact isReduced_subscheme_ker _

theorem strictTransform_eq_ker_restrict {X X₁ : Scheme.{u}} (f : X₁ ⟶ X)
    (W D₁ : X.IdealSheafData) :
    strictTransform f W D₁ =
      (((D₁.comap (Scheme.Opens.ι W.support.compl)).comap
            (f ∣_ W.support.compl)).subschemeι ≫
          Scheme.Opens.ι (f ⁻¹ᵁ W.support.compl)).ker := by
  have hUV : (W.comap f).support.compl = f ⁻¹ᵁ W.support.compl := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hcomap : (D₁.comap f).comap (Scheme.Opens.ι (f ⁻¹ᵁ W.support.compl))
      = (D₁.comap (Scheme.Opens.ι W.support.compl)).comap (f ∣_ W.support.compl) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  rw [strictTransformEqKer_2, schemeIdentity_5]
  show (Scheme.Opens.ι ((D₁.comap f).subschemeι ⁻¹ᵁ (W.comap f).support.compl) ≫
      (D₁.comap f).subschemeι).ker = _
  rw [hUV, schemeEqComap, hcomap]

theorem strictTransformIdentity_3 {X X₁ : Scheme.{u}} (f : X₁ ⟶ X)
    (W D₁ D₂ : X.IdealSheafData)
    (h : D₁.comap (Scheme.Opens.ι W.support.compl) =
      D₂.comap (Scheme.Opens.ι W.support.compl)) :
    strictTransform f W D₁ = strictTransform f W D₂ := by
  rw [strictTransform_eq_ker_restrict f W D₁, strictTransform_eq_ker_restrict f W D₂, h]

theorem isBlowupAlongIdealSheaf_of_isIso_comp {X A B : Scheme.{u}} (f : A ⟶ X) (g : B ⟶ X) (e : A ⟶ B)
    [IsIso e] (hfac : e ≫ g = f) (I : X.IdealSheafData) (hg : IsBlowupAlongIdealSheaf g I) :
    IsBlowupAlongIdealSheaf f I := by
  obtain ⟨hcart, huniv⟩ := hg
  have h1 : I.comap f = (I.comap g).comap e := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact hcart.comap_of_isOpenImmersion e
  · intro Y q hq
    obtain ⟨t, ht, huniq⟩ := huniv Y q hq
    have ht' : t ≫ g = q := ht
    refine ⟨t ≫ inv e, ?_, ?_⟩
    · show (t ≫ inv e) ≫ f = q
      rw [← hfac, Category.assoc, IsIso.inv_hom_id_assoc]
      exact ht'
    · intro y hy
      have hy' : y ≫ f = q := hy
      have hyeImpl : y ≫ e = t := by
        refine huniq _ ?_
        show (y ≫ e) ≫ g = q
        rw [Category.assoc, hfac]
        exact hy'
      rw [← hyeImpl, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem isBlowupAlongIdealSheafLimits {X X' : Scheme.{u}} {π : X' ⟶ X} {Z : X.IdealSheafData}
    (h : IsBlowupAlongIdealSheaf π Z) (U : X.Opens) :
    IsBlowupAlongIdealSheaf (Limits.pullback.snd π (Scheme.Opens.ι U)) (Z.comap (Scheme.Opens.ι U)) := by
  have hp := (isPullback_morphismRestrict π U).flip
  have hsnd : hp.isoPullback.hom ≫ Limits.pullback.snd π (Scheme.Opens.ι U) = π ∣_ U :=
    hp.isoPullback_hom_snd
  have hfac : inv hp.isoPullback.hom ≫ (π ∣_ U) = Limits.pullback.snd π (Scheme.Opens.ι U) := by
    rw [IsIso.inv_comp_eq]
    exact hsnd.symm
  exact isBlowupAlongIdealSheaf_of_isIso_comp _ (π ∣_ U) (inv hp.isoPullback.hom) hfac _ (h.restrictImpl U)

private theorem isCompact_of_subset_noetherianSpace {α : Type u} [TopologicalSpace α] (s : Set α)
    [NoetherianSpace s] (t : Set α) (ht : t ⊆ s) : IsCompact t := by
  have h1 : IsCompact ((Subtype.val : s → α) ⁻¹' t) := NoetherianSpace.isCompact _
  have h2 := h1.image continuous_subtype_val
  have h3 : (Subtype.val : s → α) '' ((Subtype.val : s → α) ⁻¹' t) = t := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy
    · intro x hx
      exact ⟨⟨x, ht hx⟩, hx, rfl⟩
  rwa [h3] at h2

private theorem isCompact_of_subset_isCompact {B : Scheme.{u}} [IsLocallyNoetherian B]
    {U : Set B} (hc : IsCompact U) {T : Set B} (hT : T ⊆ U) : IsCompact T := by
  have hcov : U ⊆ ⋃ W : B.affineOpens, (W.1 : Set B) := by
    intro x _
    have hx : x ∈ (⊤ : B.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top B] at hx
    obtain ⟨W, hW⟩ := Opens.mem_iSup.mp hx
    exact Set.mem_iUnion.mpr ⟨W, hW⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover
    (fun W : B.affineOpens => (W.1 : Set B)) (fun W => W.1.isOpen) hcov
  have hTeqImpl : T = ⋃ W ∈ (s : Set B.affineOpens), (T ∩ (W.1 : Set B)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨W, hWs, hxW⟩ := Set.mem_iUnion₂.mp (hs (hT hx))
      exact Set.mem_biUnion (show W ∈ (s : Set B.affineOpens) from hWs) ⟨hx, hxW⟩
    · intro x hx
      obtain ⟨W, -, hx'⟩ := Set.mem_iUnion₂.mp hx
      exact hx'.1
  rw [hTeqImpl]
  refine (Finset.finite_toSet s).isCompact_biUnion ?_
  intro W _
  have : IsNoetherianRing (B.presheaf.obj (Opposite.op (W.1 : B.Opens))) :=
    IsLocallyNoetherian.component_noetherian W
  have : NoetherianSpace (W.1 : Set B) := noetherianSpace_of_isAffineOpen W.1 W.2
  exact isCompact_of_subset_noetherianSpace (W.1 : Set B) (T ∩ (W.1 : Set B)) Set.inter_subset_right

private theorem quasiCompact_of_isInducing {A B : Scheme.{u}} [IsLocallyNoetherian B]
    (f : A ⟶ B) (hf : Topology.IsInducing ⇑f.base) : QuasiCompact f := by
  refine ⟨fun U _ hU' => ?_⟩
  refine hf.isCompact_iff.mpr ?_
  exact isCompact_of_subset_isCompact hU' (Set.image_preimage_subset _ _)

theorem strictTransformBound {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    {D D' : X.IdealSheafData} (h : D ≤ D') :
    strictTransform π Z D ≤ strictTransform π Z D' := by
  have hcomap : D.comap π ≤ D'.comap π := Scheme.IdealSheafData.comap_mono π h
  have hkerImpl : (D.comap π).subschemeι.ker ≤ (D'.comap π).subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
    exact hcomap
  obtain ⟨j, hfac⟩ : ∃ j : (D'.comap π).subscheme ⟶ (D.comap π).subscheme,
      j ≫ (D.comap π).subschemeι = (D'.comap π).subschemeι :=
    ⟨IsClosedImmersion.lift (D.comap π).subschemeι (D'.comap π).subschemeι hkerImpl,
      IsClosedImmersion.lift_fac _ _ _⟩
  have hle : strictTransformOpens π Z D' ≤ j ⁻¹ᵁ strictTransformOpens π Z D := by
    refine le_of_eq ?_
    show (D'.comap π).subschemeι ⁻¹ᵁ (Z.comap π).support.compl
        = (j ≫ (D.comap π).subschemeι) ⁻¹ᵁ (Z.comap π).support.compl
    rw [hfac]
  rw [strictTransformEqKer_2 π Z D, strictTransformEqKer_2 π Z D']
  refine ker_le_ker_of_comp_eq (strictTransformOpensToScheme π Z D') (strictTransformOpensToScheme π Z D)
    (j.resLE (strictTransformOpens π Z D) (strictTransformOpens π Z D') hle) ?_
  rw [schemeIdentity_5 π Z D, schemeIdentity_5 π Z D', ← Category.assoc,
    Scheme.Hom.resLE_comp_ι, Category.assoc, hfac]

theorem quasiCompactInProof {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [IsLocallyNoetherian X₁] :
    QuasiCompact (strictTransformOpensToScheme π Z D) := by
  refine quasiCompact_of_isInducing _ ?_
  have h1 : Topology.IsInducing ⇑(Scheme.Opens.ι (strictTransformOpens π Z D)).base :=
    (Scheme.Opens.ι (strictTransformOpens π Z D)).isEmbedding.toIsInducing
  have h2 : Topology.IsInducing ⇑(D.comap π).subschemeι.base :=
    (D.comap π).subschemeι.isEmbedding.toIsInducing
  have heq : ⇑(strictTransformOpensToScheme π Z D).base
      = ⇑(D.comap π).subschemeι.base ∘
        ⇑(Scheme.Opens.ι (strictTransformOpens π Z D)).base := rfl
  rw [heq]
  exact h2.comp h1

instance instQuasiCompactStrictTransformMorphism {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [IsLocallyNoetherian X₁] :
    QuasiCompact (strictTransformOpensToScheme π Z D) :=
  quasiCompactInProof π Z D

end FunctorialResolution
