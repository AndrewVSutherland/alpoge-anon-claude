import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.BlowupsOfSchemes.BlowupSequences.BlowupFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.ComapMapEqSelfOfIsPullback
import R.BlowupsOfSchemes.BlowupSequences.KernelFlatBaseChange
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace FunctorialResolution

abbrev pullbackFstSchemeAt {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SequenceOfBlowups W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.fst g g) (t.objSpec i)

abbrev pullbackSndSchemeAt {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SequenceOfBlowups W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.snd g g) (t.objSpec i)

private theorem flat_fst_of_isPullback_2 {A B C D : Scheme.{u}} {p : A ⟶ B} {q : A ⟶ C}
    {f : B ⟶ D} {h : C ⟶ D} (H : IsPullback p q f h) [AlgebraicGeometry.Flat h] :
    AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) H.flip inferInstance

private theorem isPullback_iso_hom_comp {P P' A B C : Scheme.{u}} {pf : P' ⟶ A} {psImpl : P' ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (H : IsPullback pf psImpl f g) (e : P ≅ P') :
    IsPullback (e.hom ≫ pf) (e.hom ≫ psImpl) f g := by
  have E : IsPullback e.hom (e.hom ≫ psImpl) psImpl (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h := E.paste_horiz H
  rwa [Category.id_comp] at h

theorem comap_map_center_eq_center_of_isPullback {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SequenceOfBlowups W) (n : ℕ) {X : Scheme.{u}} (π : X ⟶ Y)
    (γ : t.schemeAt n ⟶ X) [AlgebraicGeometry.Flat γ] [AlgebraicGeometry.QuasiCompact γ]
    (hsq : IsPullback γ (t.objSpec n) π g)
    (e : pullbackFstSchemeAt g t n ≅ pullbackSndSchemeAt g t n)
    (hcenterImpl : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.objSpec n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.objSpec n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.objSpec n)
      = pullback.fst (pullback.fst g g) (t.objSpec n))
    (hgamma : e.hom ≫ pullback.snd (pullback.snd g g) (t.objSpec n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.objSpec n) ≫ γ) :
    ((t.center n).map γ).comap γ = t.center n := by
  have hpbSnd : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.objSpec n))
      (pullback.fst (pullback.fst g g) (t.objSpec n)) (t.objSpec n) (pullback.snd g g) := by
    have h := isPullback_iso_hom_comp
      (IsPullback.of_hasPullback (pullback.snd g g) (t.objSpec n)).flip e
    rwa [hbase] at h
  have ContainsSpecialLinearImpl := hpbSnd.paste_vert (IsPullback.of_hasPullback g g).flip
  have hcondImpl : pullback.fst (pullback.fst g g) (t.objSpec n) ≫ pullback.fst g g
      = pullback.snd (pullback.fst g g) (t.objSpec n) ≫ t.objSpec n := pullback.condition
  rw [hcondImpl, ← hsq.w] at ContainsSpecialLinearImpl
  have comm : (e.hom ≫ pullback.snd (pullback.snd g g) (t.objSpec n)) ≫ γ
      = pullback.snd (pullback.fst g g) (t.objSpec n) ≫ γ := by
    rw [Category.assoc]
    exact hgamma
  have key : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.objSpec n))
      (pullback.snd (pullback.fst g g) (t.objSpec n)) γ γ :=
    IsPullback.of_bot ContainsSpecialLinearImpl comm hsq
  refine comap_map_eq_self_of_isPullback γ key (t.center n) ?_
  rw [Scheme.IdealSheafData.comap_comp]
  exact hcenterImpl

theorem exists_isPullback_blowup_proj_map_center {W X : Scheme.{u}} {t : SequenceOfBlowups W} {n : ℕ}
    (hn : n < t.length) {γ : t.schemeAt n ⟶ X} (hflatImpl : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    ∃ q : t.schemeAt (n + 1) ⟶ blowupImpl ((t.center n).map γ),
      q ≫ blowupImpl.proj ((t.center n).map γ) = t.transitionMapSucc n ≫ γ ∧
        IsPullback q (t.transitionMapSucc n) (blowupImpl.proj ((t.center n).map γ)) γ := by
  have := hflatImpl
  have h' : IsBlowupAlongIdealSheaf (t.transitionMapSucc n) (((t.center n).map γ).comap γ) := by
    rw [hc]
    exact t.isBlowupAlongIdealSheaf_blowupMorphism n hn
  exact (blowupImpl.isBlowupAlongIdealSheaf_proj ((t.center n).map γ)).exists_isPullback_of_flat γ h'

def toBlowupOfMapCenter {W X : Scheme.{u}} {t : SequenceOfBlowups W} {n : ℕ}
    (hn : n < t.length) {γ : t.schemeAt n ⟶ X} (hflatImpl : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    t.schemeAt (n + 1) ⟶ blowupImpl ((t.center n).map γ) :=
  (exists_isPullback_blowup_proj_map_center hn hflatImpl hc).choose

theorem toBlowupOfMapCenter_comp_proj {W X : Scheme.{u}} {t : SequenceOfBlowups W} {n : ℕ}
    (hn : n < t.length) {γ : t.schemeAt n ⟶ X} (hflatImpl : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    toBlowupOfMapCenter hn hflatImpl hc ≫ blowupImpl.proj ((t.center n).map γ) = t.transitionMapSucc n ≫ γ :=
  (exists_isPullback_blowup_proj_map_center hn hflatImpl hc).choose_spec.1

theorem isPullback_toBlowupOfMapCenter {W X : Scheme.{u}} {t : SequenceOfBlowups W} {n : ℕ}
    (hn : n < t.length) {γ : t.schemeAt n ⟶ X} (hflatImpl : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    IsPullback (toBlowupOfMapCenter hn hflatImpl hc) (t.transitionMapSucc n)
      (blowupImpl.proj ((t.center n).map γ)) γ :=
  (exists_isPullback_blowup_proj_map_center hn hflatImpl hc).choose_spec.2

theorem isPullback_toBlowupOfMapCenter_projectionToBase {W Y X : Scheme.{u}} (g : W ⟶ Y) (t : SequenceOfBlowups W)
    {n : ℕ} (hn : n < t.length) (π : X ⟶ Y) {γ : t.schemeAt n ⟶ X}
    (hflatImpl : AlgebraicGeometry.Flat γ) (hc : ((t.center n).map γ).comap γ = t.center n)
    (hsq : IsPullback γ (t.objSpec n) π g) :
    IsPullback (toBlowupOfMapCenter hn hflatImpl hc) (t.objSpec (n + 1))
      (blowupImpl.proj ((t.center n).map γ) ≫ π) g := by
  have h := (isPullback_toBlowupOfMapCenter hn hflatImpl hc).paste_vert hsq
  rwa [← t.projectionToBase_succ n] at h

theorem toBlowupOfMapCenter_cocycle {W Y X : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SequenceOfBlowups W) {n : ℕ} (hn : n < t.length) (π : X ⟶ Y)
    {γ : t.schemeAt n ⟶ X} (hflatImpl : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n)
    (isPullbackInProof_3 : IsPullback γ (t.objSpec n) π g)
    (e : pullbackFstSchemeAt g t n ≅ pullbackSndSchemeAt g t n)
    (e' : pullbackFstSchemeAt g t (n + 1) ≅ pullbackSndSchemeAt g t (n + 1))
    (hee : e'.hom ≫ t.pullbackTransitionMap (pullback.snd g g) (Nat.le_succ n)
      = t.pullbackTransitionMap (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (hgamma : e.hom ≫ pullback.snd (pullback.snd g g) (t.objSpec n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.objSpec n) ≫ γ) :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.objSpec (n + 1)) ≫ toBlowupOfMapCenter hn hflatImpl hc
      = pullback.snd (pullback.fst g g) (t.objSpec (n + 1)) ≫ toBlowupOfMapCenter hn hflatImpl hc := by
  have := hflatImpl
  have hfst : AlgebraicGeometry.Flat (pullback.fst g g) :=
    flat_fst_of_isPullback_2 (IsPullback.of_hasPullback g g)
  have hdc : AlgebraicGeometry.Flat (toBlowupOfMapCenter hn hflatImpl hc) :=
    flat_fst_of_isPullback_2 (isPullback_toBlowupOfMapCenter hn hflatImpl hc)
  have hsnd1 : pullback.snd (pullback.fst g g) (t.objSpec (n + 1)) ≫ t.transitionMapSucc n
      = t.pullbackTransitionMap (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.objSpec n) :=
    (t.pullbackTransitionMap_snd (pullback.fst g g) (Nat.le_succ n)).symm
  have hsnd2 : pullback.snd (pullback.snd g g) (t.objSpec (n + 1)) ≫ t.transitionMapSucc n
      = t.pullbackTransitionMap (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.objSpec n) :=
    (t.pullbackTransitionMap_snd (pullback.snd g g) (Nat.le_succ n)).symm
  have hsnd1' : pullback.snd (pullback.fst g g) (t.objSpec (n + 1)) ≫ t.transitionMapSucc n ≫ γ
      = t.pullbackTransitionMap (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.objSpec n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, hsnd1]
  have hsnd2' : pullback.snd (pullback.snd g g) (t.objSpec (n + 1)) ≫ t.transitionMapSucc n ≫ γ
      = t.pullbackTransitionMap (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.objSpec n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, hsnd2]
  have hk : IsLocallyGeneratedByNonZeroDivisor (((t.center n).map γ).comap
      (pullback.snd (pullback.fst g g) (t.objSpec (n + 1)) ≫
        toBlowupOfMapCenter hn hflatImpl hc ≫ blowupImpl.proj ((t.center n).map γ))) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact IsLocallyGeneratedByNonZeroDivisor.comap_of_flat
      (IsLocallyGeneratedByNonZeroDivisor.comap_of_flat (blowupImpl.isBlowupAlongIdealSheaf_proj ((t.center n).map γ)).1
        (toBlowupOfMapCenter hn hflatImpl hc)) _
  refine IsBlowupAlongIdealSheaf.hom_ext_of_comp_eq (blowupImpl.isBlowupAlongIdealSheaf_proj ((t.center n).map γ)) hk ?_ ?_
  · simp only [Category.assoc]
    rw [toBlowupOfMapCenter_comp_proj hn hflatImpl hc, hsnd2', hsnd1', ← Category.assoc, hee,
      Category.assoc, hgamma]
  · rw [Category.assoc]

structure DescendedBlowupData {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SequenceOfBlowups W) (n : ℕ)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.schemeAt n ⟶ X)
    (e' : pullbackFstSchemeAt g t (n + 1) ≅ pullbackSndSchemeAt g t (n + 1)) where
  total : Scheme.{u}
  totalStruct : total ⟶ Y
  down : total ⟶ X
  totalSpaceIdealSheafData : X.IdealSheafData
  totalComparison : t.schemeAt (n + 1) ⟶ total
  center_comap : totalSpaceIdealSheafData.comap γ = t.center n
  isBlowup_down : IsBlowupAlongIdealSheaf down totalSpaceIdealSheafData
  sq_comm : totalComparison ≫ down = t.transitionMapSucc n ≫ γ
  isPullback_sq : IsPullback totalComparison (t.transitionMapSucc n) down γ
  isPullback_base : IsPullback totalComparison (t.objSpec (n + 1)) totalStruct g
  hom_comparison :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.objSpec (n + 1)) ≫ totalComparison
      = pullback.snd (pullback.fst g g) (t.objSpec (n + 1)) ≫ totalComparison
  structY_eq : totalStruct = down ≫ π

def descendedBlowupData {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SequenceOfBlowups W) {n : ℕ} (hn : n < t.length)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.schemeAt n ⟶ X)
    (hsq : IsPullback γ (t.objSpec n) π g)
    (e : pullbackFstSchemeAt g t n ≅ pullbackSndSchemeAt g t n)
    (e' : pullbackFstSchemeAt g t (n + 1) ≅ pullbackSndSchemeAt g t (n + 1))
    (hee : e'.hom ≫ t.pullbackTransitionMap (pullback.snd g g) (Nat.le_succ n)
      = t.pullbackTransitionMap (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (hcenterImpl : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.objSpec n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.objSpec n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.objSpec n)
      = pullback.fst (pullback.fst g g) (t.objSpec n))
    (hgamma : e.hom ≫ pullback.snd (pullback.snd g g) (t.objSpec n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.objSpec n) ≫ γ) :
    DescendedBlowupData g t n π γ e' :=
  haveI hfl : AlgebraicGeometry.Flat γ := flat_fst_of_isPullback_2 hsq
  haveI haveIAlgebraicGeometry_2 : AlgebraicGeometry.QuasiCompact γ := quasiCompact_of_isPullback hsq.flip
  have hc : ((t.center n).map γ).comap γ = t.center n :=
    comap_map_center_eq_center_of_isPullback g t n π γ hsq e hcenterImpl hbase hgamma
  { total := blowupImpl ((t.center n).map γ)
    totalStruct := blowupImpl.proj ((t.center n).map γ) ≫ π
    down := blowupImpl.proj ((t.center n).map γ)
    totalSpaceIdealSheafData := (t.center n).map γ
    totalComparison := toBlowupOfMapCenter hn hfl hc
    center_comap := hc
    isBlowup_down := blowupImpl.isBlowupAlongIdealSheaf_proj ((t.center n).map γ)
    sq_comm := toBlowupOfMapCenter_comp_proj hn hfl hc
    isPullback_sq := isPullback_toBlowupOfMapCenter hn hfl hc
    isPullback_base := isPullback_toBlowupOfMapCenter_projectionToBase g t hn π hfl hc hsq
    hom_comparison := toBlowupOfMapCenter_cocycle g t hn π hfl hc hsq e e' hee hgamma
    structY_eq := rfl }

end FunctorialResolution
