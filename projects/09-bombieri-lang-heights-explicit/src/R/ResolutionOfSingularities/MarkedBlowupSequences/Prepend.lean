import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MarkedBlowupSequences.DimensionRecursion
import R.ResolutionOfSingularities.MarkedBlowupSequences.DivisorReductionSeqFromLowerDim
import R.ResolutionOfSingularities.MonomialPrincipalization.SequenceOfBlowupsPullback
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

namespace SequenceOfBlowupsPullback

variable {X X' : Scheme.{u}}

def prependIndex (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | (n + 1) => f n + 1

@[simp] theorem prependIndex_zero (f : ℕ → ℕ) : prependIndex f 0 = 0 := rfl

@[simp] theorem prependIndex_succ (f : ℕ → ℕ) (n : ℕ) : prependIndex f (n + 1) = f n + 1 := rfl

def natSuccAbove (f : ℕ → ℕ) : ℕ → ℕ := fun j => f j + 1

@[simp] theorem succIndex_apply (f : ℕ → ℕ) (j : ℕ) : natSuccAbove f j = f j + 1 := rfl

private theorem prepend_schemeAt_zero_2 (Z : X.IdealSheafData) (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z)
    (d : BlowupSequenceData X) : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.schemeAt 0 = X :=
  (BlowupSequenceData.toSequenceOfBlowups_schemeAt (BlowupSequenceData.prependImpl Z hZImpl d) 0).trans
    (BlowupSequenceData.prepend_schemeAt_zero Z hZImpl d)

private theorem prepend_schemeAt_succ_2 (Z : X.IdealSheafData) (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z)
    (d : BlowupSequenceData X) (n : ℕ) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.schemeAt (n + 1) = d.toSequenceOfBlowupsAux.schemeAt n :=
  (BlowupSequenceData.toSequenceOfBlowups_schemeAt (BlowupSequenceData.prependImpl Z hZImpl d) (n + 1)).trans
    ((BlowupSequenceData.prepend_schemeAt_succ Z hZImpl d n).trans (BlowupSequenceData.toSequenceOfBlowups_schemeAt d n).symm)

private theorem prepend_length_2 (Z : X.IdealSheafData) (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z)
    (d : BlowupSequenceData X) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.length = d.toSequenceOfBlowupsAux.length + 1 := by
  rw [BlowupSequenceData.toSequenceOfBlowups_length, BlowupSequenceData.prepend_length, BlowupSequenceData.toSequenceOfBlowups_length]

private theorem le_length_of_succ_le_prepend_length (Z : X.IdealSheafData) (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z)
    (d : BlowupSequenceData X) (n : ℕ)
    (h : n + 1 ≤ (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.length) : n ≤ d.toSequenceOfBlowupsAux.length := by
  rw [prepend_length_2] at h
  omega

private def prependMapOfLELength {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) :
    ∀ j : ℕ, j ≤ (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length →
      ((BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.schemeAt j ⟶
        (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.schemeAt (prependIndex c.idx j))
  | 0, _ =>
      eqToHom (prepend_schemeAt_zero_2 (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (prepend_schemeAt_zero_2 Z hZImpl d).symm
  | (n + 1), h =>
      eqToHom (prepend_schemeAt_succ_2 (Z.comap φ) hZ' d' n) ≫
        c.map n (le_length_of_succ_le_prepend_length (Z.comap φ) hZ' d' n h) ≫
        eqToHom (prepend_schemeAt_succ_2 Z hZImpl d (c.idx n)).symm

private theorem prependIndex_length_eq_prepend_length {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) :
    prependIndex c.idx (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length =
      (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.length := by
  rw [prepend_length_2, prepend_length_2, prependIndex_succ, c.idx_length]

private theorem prependIndex_lt_prepend_length {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length) :
    prependIndex c.idx j < (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.length := by
  have hlen' := prepend_length_2 (Z.comap φ) hZ' d'
  have hlen := prepend_length_2 Z hZImpl d
  rw [hlen'] at hj
  rw [hlen]
  cases j with
  | zero =>
      simp only [prependIndex_zero]
      omega
  | succ n =>
      have hn : n < d'.toSequenceOfBlowupsAux.length := by omega
      have hc := c.idx_lt n hn
      simp only [prependIndex_succ]
      omega

private theorem prependIndex_lt_prependIndex_succ {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hasStrictNormalCrossingsWith_6 : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length) :
    prependIndex c.idx j < prependIndex c.idx (j + 1) := by
  cases j with
  | zero =>
      simp only [prependIndex_zero, prependIndex_succ]
      omega
  | succ n =>
      have hn : n < d'.toSequenceOfBlowupsAux.length := by
        rw [prepend_length_2] at hj
        omega
      have hstepImpl : c.idx n < c.idx (n + 1) := c.idx_strictMono n hn
      simp only [prependIndex_succ]
      omega

private theorem prepend_projectionToBase_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) (n : ℕ) :
    (BlowupSequenceData.prependImpl Z hZImpl d).proj (n + 1) = d.proj n := by
  induction n with
  | zero =>
      rw [BlowupSequenceData.projIdentity_2 (BlowupSequenceData.prependImpl Z hZImpl d) 0,
        BlowupSequenceData.prepend_blowupMorphism_zero Z hZImpl d,
        BlowupSequenceData.projectionToBase_zero_2 (BlowupSequenceData.prependImpl Z hZImpl d)]
      exact (Category.comp_id _).trans (BlowupSequenceData.projectionToBase_zero_2 d).symm
  | succ m ih =>
      rw [BlowupSequenceData.projIdentity_2 (BlowupSequenceData.prependImpl Z hZImpl d) (m + 1),
        BlowupSequenceData.prepend_blowupMorphism_succ Z hZImpl d m, ih]
      exact (BlowupSequenceData.projIdentity_2 d m).symm

private theorem prepend_toSequenceOfBlowups_projectionToBase_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec 0 = 𝟙 Y :=
  (BlowupSequenceData.toSequenceOfBlowups_projectionToBase (BlowupSequenceData.prependImpl Z hZImpl d) 0).trans
    ((BlowupSequenceData.projectionToBase_zero_2 (BlowupSequenceData.prependImpl Z hZImpl d)).trans rfl)

private theorem prepend_toSequenceOfBlowups_projectionToBase_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) (n : ℕ) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec (n + 1) = d.toSequenceOfBlowupsAux.objSpec n :=
  (BlowupSequenceData.toSequenceOfBlowups_projectionToBase (BlowupSequenceData.prependImpl Z hZImpl d) (n + 1)).trans
    ((prepend_projectionToBase_succ Z hZImpl d n).trans (BlowupSequenceData.toSequenceOfBlowups_projectionToBase d n).symm)

private theorem eqToHom_comp_comp_eqToHom_refl {A B : Scheme.{u}} (f : A ⟶ B) (h1 : A = A)
    (h2 : B = B) : eqToHom h1 ≫ f ≫ eqToHom h2 = f := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem prependComparisonMap_zero {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length) :
    prependMapOfLELength c Z hZImpl hZ' 0 hj = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem prependComparisonMap_succ {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) (n : ℕ)
    (h : n + 1 ≤ (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length)
    (hn : n ≤ d'.toSequenceOfBlowupsAux.length) :
    prependMapOfLELength c Z hZImpl hZ' (n + 1) h = c.map n hn := by
  show eqToHom (prepend_schemeAt_succ_2 (Z.comap φ) hZ' d' n) ≫
      c.map n (le_length_of_succ_le_prepend_length (Z.comap φ) hZ' d' n h) ≫
      eqToHom (prepend_schemeAt_succ_2 Z hZImpl d (c.idx n)).symm = c.map n hn
  exact eqToHom_comp_comp_eqToHom_refl (c.map n hn) (prepend_schemeAt_succ_2 (Z.comap φ) hZ' d' n)
    (prepend_schemeAt_succ_2 Z hZImpl d (c.idx n)).symm

private theorem isPullback_prependComparisonMap_zero {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length) :
    IsPullback (prependMapOfLELength c Z hZImpl hZ' 0 hj)
      ((BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.objSpec 0)
      ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec (prependIndex c.idx 0)) φ := by
  have key : IsPullback φ (𝟙 X') (𝟙 X) φ := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  have h1 : prependMapOfLELength c Z hZImpl hZ' 0 hj = φ := prependComparisonMap_zero c Z hZImpl hZ' hj
  have h2 : (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.objSpec 0 = 𝟙 X' :=
    prepend_toSequenceOfBlowups_projectionToBase_zero (Z.comap φ) hZ' d'
  have h3 : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec (prependIndex c.idx 0) = 𝟙 X :=
    prepend_toSequenceOfBlowups_projectionToBase_zero Z hZImpl d
  rw [h1, h2, h3]
  exact key

private theorem isPullback_prependComparisonMap_succ {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) (n : ℕ)
    (hj : n + 1 ≤ (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length) :
    IsPullback (prependMapOfLELength c Z hZImpl hZ' (n + 1) hj)
      ((BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.objSpec (n + 1))
      ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec (prependIndex c.idx (n + 1))) φ := by
  have h1 : prependMapOfLELength c Z hZImpl hZ' (n + 1) hj =
      c.map n (le_length_of_succ_le_prepend_length (Z.comap φ) hZ' d' n hj) :=
    prependComparisonMap_succ c Z hZImpl hZ' n hj (le_length_of_succ_le_prepend_length (Z.comap φ) hZ' d' n hj)
  have h2 : (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.objSpec (n + 1) =
      d'.toSequenceOfBlowupsAux.objSpec n := prepend_toSequenceOfBlowups_projectionToBase_succ (Z.comap φ) hZ' d' n
  have h3 : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec (prependIndex c.idx (n + 1)) =
      d.toSequenceOfBlowupsAux.objSpec (c.idx n) := prepend_toSequenceOfBlowups_projectionToBase_succ Z hZImpl d (c.idx n)
  rw [h1, h2, h3]
  exact c.isPullback n (le_length_of_succ_le_prepend_length (Z.comap φ) hZ' d' n hj)

private theorem isPullback_prependComparisonMap {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j ≤ (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length) :
    IsPullback (prependMapOfLELength c Z hZImpl hZ' j hj)
      ((BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.objSpec j)
      ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec (prependIndex c.idx j)) φ := by
  cases j with
  | zero => exact isPullback_prependComparisonMap_zero c Z hZImpl hZ' _
  | succ n => exact isPullback_prependComparisonMap_succ c Z hZImpl hZ' n _

private theorem comp_eq_comp_of_heq {A' B' A B Y' Y V' V : Scheme.{u}}
    (e0Impl : A' = Y') (e1' : B' = V') (e0 : A = Y) (e1 : B = V)
    {s' : V' ⟶ Y'} {ψ : Y' ⟶ Y} {m : V' ⟶ V} {s : V ⟶ Y}
    (hw : m ≫ s = s' ≫ ψ)
    {L1 : B' ⟶ A'} {L2 : A' ⟶ A} {R1Impl : B' ⟶ B} {R2Impl : B ⟶ A}
    (hL1Impl : HEq L1 s') (hL2 : HEq L2 ψ) (hR1 : HEq R1Impl m) (hR2Impl : HEq R2Impl s) :
    L1 ≫ L2 = R1Impl ≫ R2Impl := by
  subst e0Impl
  subst e1'
  subst e0
  subst e1
  have h1 : L1 = s' := eq_of_heq hL1Impl
  have h2 : L2 = ψ := eq_of_heq hL2
  have h3 : R1Impl = m := eq_of_heq hR1
  have h4 : R2Impl = s := eq_of_heq hR2Impl
  rw [h1, h2, h3, h4, hw]

private theorem prepend_blowupMorphism_succ_2 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) (n : ℕ) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapSucc (n + 1) = d.toSequenceOfBlowupsAux.transitionMapSucc n := by
  rw [BlowupSequenceData.toSequenceOfBlowups_blowupMorphism, BlowupSequenceData.toSequenceOfBlowups_blowupMorphism, BlowupSequenceData.prepend_blowupMorphism_succ]

private theorem prepend_blowupMorphism_zero_eq_projectionToBase {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapSucc 0 = d.toSequenceOfBlowupsAux.objSpec 0 := by
  rw [BlowupSequenceData.toSequenceOfBlowups_blowupMorphism, BlowupSequenceData.prepend_blowupMorphism_zero, SequenceOfBlowups.projectionToBase_zero,
    BlowupSequenceData.toSequenceOfBlowups_isoObjZero]

private theorem prepend_transitionMap_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) (m : ℕ) (h : 0 ≤ m) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapImpl h =
      (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec m := by
  rw [SequenceOfBlowups.projectionToBase_def, BlowupSequenceData.toSequenceOfBlowups_isoObjZero, BlowupSequenceData.prepend_isoObjZero,
    Iso.refl_hom]
  exact (Category.comp_id _).symm

private theorem prepend_transitionMap_succ_self {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) (n : ℕ) (h : n + 1 ≤ n + 1 + 1)
    (h' : n ≤ n + 1) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapImpl h = d.toSequenceOfBlowupsAux.transitionMapImpl h' :=
  ((SequenceOfBlowups.blowupMorphism_eq_transitionMap (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux (n + 1)).symm.trans
      (prepend_blowupMorphism_succ_2 Z hZImpl d n)).trans
    (SequenceOfBlowups.blowupMorphism_eq_transitionMap d.toSequenceOfBlowupsAux n)

private theorem prepend_transitionMap_succ_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) {a b : ℕ} (hab : a ≤ b)
    (h : a + 1 ≤ b + 1) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapImpl h = d.toSequenceOfBlowupsAux.transitionMapImpl hab := by
  revert h
  induction b, hab using Nat.le_induction with
  | base =>
      intro h
      exact (SequenceOfBlowups.transitionMap_self (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux h).trans
        (SequenceOfBlowups.transitionMap_self d.toSequenceOfBlowupsAux (le_refl a)).symm
  | succ m hm ih =>
      intro h
      have e1 : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapImpl (Nat.add_le_add_right hm 1) =
          d.toSequenceOfBlowupsAux.transitionMapImpl hm := ih (Nat.add_le_add_right hm 1)
      have e2 : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapImpl (Nat.le_succ (m + 1)) =
          d.toSequenceOfBlowupsAux.transitionMapImpl (Nat.le_succ m) :=
        prepend_transitionMap_succ_self Z hZImpl d m (Nat.le_succ (m + 1)) (Nat.le_succ m)
      have e3Impl : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapImpl h =
          (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapImpl (Nat.le_succ (m + 1)) ≫
            (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapImpl (Nat.add_le_add_right hm 1) :=
        (SequenceOfBlowups.transitionMap_trans (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux
          (Nat.add_le_add_right hm 1) (Nat.le_succ (m + 1))).symm
      rw [e3Impl, e1, e2]
      exact SequenceOfBlowups.transitionMap_trans d.toSequenceOfBlowupsAux hm (Nat.le_succ m)

private theorem blowupMorphism_comp_prependComparisonMap {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length) :
    (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.transitionMapSucc j ≫
        prependMapOfLELength c Z hZImpl hZ' j (le_of_lt hj) =
      prependMapOfLELength c Z hZImpl hZ' (j + 1) hj ≫
        (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapImpl
          (le_of_lt (prependIndex_lt_prependIndex_succ c Z hZImpl hZ' j hj)) := by
  cases j with
  | zero =>
      have hlen : 0 ≤ d'.toSequenceOfBlowupsAux.length := Nat.zero_le _
      refine comp_eq_comp_of_heq (prepend_schemeAt_zero_2 (Z.comap φ) hZ' d')
        (prepend_schemeAt_succ_2 (Z.comap φ) hZ' d' 0)
        (prepend_schemeAt_zero_2 Z hZImpl d)
        (prepend_schemeAt_succ_2 Z hZImpl d (c.idx 0))
        ((c.isPullback 0 hlen).w) ?_ ?_ ?_ ?_
      · exact heq_of_eq (prepend_blowupMorphism_zero_eq_projectionToBase (Z.comap φ) hZ' d')
      · exact heq_of_eq (prependComparisonMap_zero c Z hZImpl hZ' (le_of_lt hj))
      · exact heq_of_eq (prependComparisonMap_succ c Z hZImpl hZ' 0 hj hlen)
      · exact heq_of_eq ((prepend_transitionMap_zero Z hZImpl d (c.idx 0 + 1) (Nat.zero_le _)).trans
          (prepend_toSequenceOfBlowups_projectionToBase_succ Z hZImpl d (c.idx 0)))
  | succ n =>
      have hn : n < d'.toSequenceOfBlowupsAux.length := by
        have hlen := prepend_length_2 (Z.comap φ) hZ' d'
        omega
      refine comp_eq_comp_of_heq (prepend_schemeAt_succ_2 (Z.comap φ) hZ' d' n)
        (prepend_schemeAt_succ_2 (Z.comap φ) hZ' d' (n + 1))
        (prepend_schemeAt_succ_2 Z hZImpl d (c.idx n))
        (prepend_schemeAt_succ_2 Z hZImpl d (c.idx (n + 1)))
        ((c.step n hn).symm) ?_ ?_ ?_ ?_
      · exact heq_of_eq (prepend_blowupMorphism_succ_2 (Z.comap φ) hZ' d' n)
      · exact heq_of_eq (prependComparisonMap_succ c Z hZImpl hZ' n (le_of_lt hj) (le_of_lt hn))
      · exact heq_of_eq (prependComparisonMap_succ c Z hZImpl hZ' (n + 1) hj hn)
      · exact heq_of_eq (prepend_transitionMap_succ_succ Z hZImpl d (le_of_lt (c.idx_strictMono n hn))
          (Nat.add_le_add_right (le_of_lt (c.idx_strictMono n hn)) 1))

private theorem comap_eq_comap_eqToHom_comp_comp_eqToHom_of_heq {A A' B B' : Scheme.{u}} (hA : A' = A) (hB : B = B')
    (g : A ⟶ B) (J : B.IdealSheafData) (K : A.IdealSheafData) (hK : K = J.comap g)
    (J' : A'.IdealSheafData) (Jb : B'.IdealSheafData)
    (hJb : HEq Jb J) (hJ' : HEq J' K) :
    J' = Jb.comap (eqToHom hA ≫ g ≫ eqToHom hB) := by
  subst hA
  subst hB
  have e1 : Jb = J := eq_of_heq hJb
  have e2 : J' = K := eq_of_heq hJ'
  rw [e1, e2, hK]
  simp

private theorem prepend_center_eq_comap_prependIndex {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length) :
    (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.center j =
      ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center (prependIndex c.idx j)).comap
        (prependMapOfLELength c Z hZImpl hZ' j (le_of_lt hj)) := by
  cases j with
  | zero =>
      refine comap_eq_comap_eqToHom_comp_comp_eqToHom_of_heq (prepend_schemeAt_zero_2 (Z.comap φ) hZ' d')
        (prepend_schemeAt_zero_2 Z hZImpl d).symm φ Z (Z.comap φ) rfl
        ((BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.center 0)
        ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center 0) ?_ ?_
      · exact heq_of_eq ((BlowupSequenceData.toSequenceOfBlowups_center (BlowupSequenceData.prependImpl Z hZImpl d) 0).trans
          (BlowupSequenceData.prepend_center_zero Z hZImpl d))
      · exact heq_of_eq
          ((BlowupSequenceData.toSequenceOfBlowups_center (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d') 0).trans
            (BlowupSequenceData.prepend_center_zero (Z.comap φ) hZ' d'))
  | succ n =>
      have hlen : (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length
          = d'.toSequenceOfBlowupsAux.length + 1 := prepend_length_2 (Z.comap φ) hZ' d'
      have hn' : n < d'.toSequenceOfBlowupsAux.length := by omega
      refine comap_eq_comap_eqToHom_comp_comp_eqToHom_of_heq (prepend_schemeAt_succ_2 (Z.comap φ) hZ' d' n)
        (prepend_schemeAt_succ_2 Z hZImpl d (c.idx n)).symm (c.map n (le_of_lt hn'))
        (d.toSequenceOfBlowupsAux.center (c.idx n)) (d'.toSequenceOfBlowupsAux.center n) (c.center_comap n hn')
        ((BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.center (n + 1))
        ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center (c.idx n + 1)) ?_ ?_
      · exact heq_of_eq
          ((BlowupSequenceData.toSequenceOfBlowups_center (BlowupSequenceData.prependImpl Z hZImpl d) (c.idx n + 1)).trans
            ((BlowupSequenceData.prepend_center_succ Z hZImpl d (c.idx n)).trans
              (BlowupSequenceData.toSequenceOfBlowups_center d (c.idx n)).symm))
      · exact heq_of_eq
          ((BlowupSequenceData.toSequenceOfBlowups_center (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d') (n + 1)).trans
            ((BlowupSequenceData.prepend_center_succ (Z.comap φ) hZ' d' n).trans
              (BlowupSequenceData.toSequenceOfBlowups_center d' n).symm))

private theorem prepend_center_ne_top {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hasStrictNormalCrossingsWith_6 : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) (hNeInProof : Z.comap φ ≠ ⊤) (j : ℕ)
    (hj : j < (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length) :
    (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.center j ≠ ⊤ := by
  have hlen : (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length = d'.toSequenceOfBlowupsAux.length + 1 :=
    prepend_length_2 (Z.comap φ) hZ' d'
  cases j with
  | zero =>
      have h0 : (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.center 0 = Z.comap φ :=
        (BlowupSequenceData.toSequenceOfBlowups_center (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d') 0).trans
          (BlowupSequenceData.prepend_center_zero (Z.comap φ) hZ' d')
      intro htop
      exact hNeInProof (h0.symm.trans htop)
  | succ n =>
      have hn : n < d'.toSequenceOfBlowupsAux.length := by omega
      have h1 : (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.center (n + 1) =
          d'.toSequenceOfBlowupsAux.center n :=
        (BlowupSequenceData.toSequenceOfBlowups_center (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d') (n + 1)).trans
          ((BlowupSequenceData.prepend_center_succ (Z.comap φ) hZ' d' n).trans
            (BlowupSequenceData.toSequenceOfBlowups_center d' n).symm)
      intro htop
      exact c.center_ne_top n hn (h1.symm.trans htop)

private theorem prepend_center_succ_2 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) (n : ℕ) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center (n + 1) = d.toSequenceOfBlowupsAux.center n :=
  (BlowupSequenceData.toSequenceOfBlowups_center (BlowupSequenceData.prependImpl Z hZImpl d) (n + 1)).trans
    ((BlowupSequenceData.prepend_center_succ Z hZImpl d n).trans (BlowupSequenceData.toSequenceOfBlowups_center d n).symm)

private theorem ne_projectionToBase_of_forall_prependIndex_ne {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) (i : ℕ)
    (hi : i < (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.length)
    (hmiss : ∀ j : ℕ, j < (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length →
      prependIndex c.idx j ≠ i)
    (z : ↥((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.schemeAt i))
    (hz : z ∈ ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec i).base z := by
  have hlen' : (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length = d'.toSequenceOfBlowupsAux.length + 1 :=
    prepend_length_2 (Z.comap φ) hZ' d'
  have hlen : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.length = d.toSequenceOfBlowupsAux.length + 1 :=
    prepend_length_2 Z hZImpl d
  have h0 : prependIndex c.idx 0 ≠ i := hmiss 0 (by omega)
  rw [prependIndex_zero] at h0
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  have hn : n < d.toSequenceOfBlowupsAux.length := by omega
  have hmiss' : ∀ m : ℕ, m < d'.toSequenceOfBlowupsAux.length → c.idx m ≠ n := by
    intro m hm hmn
    exact hmiss (m + 1) (by omega) (by rw [prependIndex_succ, hmn])
  have hzcImpl : z ∈ (d.toSequenceOfBlowupsAux.center n).support := by
    have hz2 := hz
    rw [prepend_center_succ_2 Z hZImpl d n] at hz2
    exact hz2
  intro heq
  refine c.omitted n hn hmiss' z hzcImpl x' ?_
  rw [← prepend_toSequenceOfBlowups_projectionToBase_succ Z hZImpl d n]
  exact heq

def prependImpl {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) (hNeInProof : Z.comap φ ≠ ⊤) :
    SequenceOfBlowupsPullback φ (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux
      (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux where
  idx := prependIndex c.idx
  map := prependMapOfLELength c Z hZImpl hZ'
  idx_length := prependIndex_length_eq_prepend_length c Z hZImpl hZ'
  idx_lt := prependIndex_lt_prepend_length c Z hZImpl hZ'
  idx_strictMono := prependIndex_lt_prependIndex_succ c Z hZImpl hZ'
  isPullback := isPullback_prependComparisonMap c Z hZImpl hZ'
  step := blowupMorphism_comp_prependComparisonMap c Z hZImpl hZ'
  center_comap := prepend_center_eq_comap_prependIndex c Z hZImpl hZ'
  center_ne_top := prepend_center_ne_top c Z hZImpl hZ' hNeInProof
  omitted := ne_projectionToBase_of_forall_prependIndex_ne c Z hZImpl hZ'

private def mapToPrependSuccIndex {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.toSequenceOfBlowupsAux.length) :
    d'.toSequenceOfBlowupsAux.schemeAt j ⟶ (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.schemeAt (natSuccAbove c.idx j) :=
  c.map j hj ≫ eqToHom (prepend_schemeAt_succ_2 Z hZImpl d (c.idx j)).symm

private theorem succIndex_length_eq_prepend_length {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) :
    natSuccAbove c.idx d'.toSequenceOfBlowupsAux.length = (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.length := by
  rw [succIndex_apply, prepend_length_2, c.idx_length]

private theorem succIndex_lt_prepend_length {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (j : ℕ) (hj : j < d'.toSequenceOfBlowupsAux.length) :
    natSuccAbove c.idx j < (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.length := by
  have hlen : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.length = d.toSequenceOfBlowupsAux.length + 1 :=
    prepend_length_2 Z hZImpl d
  have hc : c.idx j < d.toSequenceOfBlowupsAux.length := c.idx_lt j hj
  rw [hlen, succIndex_apply]
  omega

private theorem succIndex_lt_succIndex_succ {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hasStrictNormalCrossingsWith_6 : IsBlowupAlongIdealSheaf (𝟙 X) Z) (j : ℕ) (hj : j < d'.toSequenceOfBlowupsAux.length) :
    natSuccAbove c.idx j < natSuccAbove c.idx (j + 1) := by
  have h : c.idx j < c.idx (j + 1) := c.idx_strictMono j hj
  simp only [succIndex_apply]
  omega

private theorem isPullback_comparisonMapOfComapEqTop {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.toSequenceOfBlowupsAux.length) :
    IsPullback (mapToPrependSuccIndex c Z hZImpl j hj) (d'.toSequenceOfBlowupsAux.objSpec j)
      ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec (natSuccAbove c.idx j)) φ := by
  have h1 : mapToPrependSuccIndex c Z hZImpl j hj = c.map j hj := by
    show c.map j hj ≫ 𝟙 (d.toSequenceOfBlowupsAux.schemeAt (c.idx j)) = c.map j hj
    simp
  have h2 : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec (natSuccAbove c.idx j) =
      d.toSequenceOfBlowupsAux.objSpec (c.idx j) := prepend_toSequenceOfBlowups_projectionToBase_succ Z hZImpl d (c.idx j)
  rw [h1, h2]
  exact c.isPullback j hj

private theorem comp_eqToHom_refl {A B : Scheme.{u}} (f : A ⟶ B) (h : B = B) :
    f ≫ eqToHom h = f := by
  rw [eqToHom_refl, Category.comp_id]

private theorem comparisonMapOfComapEqTop_eq_map {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.toSequenceOfBlowupsAux.length) :
    mapToPrependSuccIndex c Z hZImpl j hj = c.map j hj :=
  comp_eqToHom_refl (c.map j hj) (prepend_schemeAt_succ_2 Z hZImpl d (c.idx j)).symm

private theorem blowupMorphism_comp_comparisonMapOfComapEqTop {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (j : ℕ) (hj : j < d'.toSequenceOfBlowupsAux.length) :
    d'.toSequenceOfBlowupsAux.transitionMapSucc j ≫ mapToPrependSuccIndex c Z hZImpl j (le_of_lt hj) =
      mapToPrependSuccIndex c Z hZImpl (j + 1) hj ≫
        (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapImpl
          (le_of_lt (succIndex_lt_succIndex_succ c Z hZImpl j hj)) := by
  have h1 : mapToPrependSuccIndex c Z hZImpl j (le_of_lt hj) = c.map j (le_of_lt hj) :=
    comparisonMapOfComapEqTop_eq_map c Z hZImpl j (le_of_lt hj)
  have h2 : mapToPrependSuccIndex c Z hZImpl (j + 1) hj = c.map (j + 1) hj :=
    comparisonMapOfComapEqTop_eq_map c Z hZImpl (j + 1) hj
  have hdownImpl : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapImpl
        (le_of_lt (succIndex_lt_succIndex_succ c Z hZImpl j hj)) =
      d.toSequenceOfBlowupsAux.transitionMapImpl (le_of_lt (c.idx_strictMono j hj)) :=
    prepend_transitionMap_succ_succ Z hZImpl d (le_of_lt (c.idx_strictMono j hj))
      (le_of_lt (succIndex_lt_succIndex_succ c Z hZImpl j hj))
  rw [h1, h2, hdownImpl]
  exact c.step j hj

private theorem comap_eq_comap_comp_eqToHom_of_heq {A B B' : Scheme.{u}} (hB : B = B') (g : A ⟶ B)
    (J : B.IdealSheafData) (J' : B'.IdealSheafData) (K : A.IdealSheafData)
    (hK : K = J.comap g) (hJImpl : HEq J' J) :
    K = J'.comap (g ≫ eqToHom hB) := by
  subst hB
  have h1 : J' = J := eq_of_heq hJImpl
  subst h1
  rw [hK]
  simp

private theorem center_eq_comap_prepend_center_succIndex {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (j : ℕ) (hj : j < d'.toSequenceOfBlowupsAux.length) :
    d'.toSequenceOfBlowupsAux.center j =
      ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center (natSuccAbove c.idx j)).comap
        (mapToPrependSuccIndex c Z hZImpl j (le_of_lt hj)) := by
  have hc : d'.toSequenceOfBlowupsAux.center j =
      (d.toSequenceOfBlowupsAux.center (c.idx j)).comap (c.map j (le_of_lt hj)) := c.center_comap j hj
  have hJImpl : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center (c.idx j + 1) =
      d.toSequenceOfBlowupsAux.center (c.idx j) :=
    (BlowupSequenceData.toSequenceOfBlowups_center (BlowupSequenceData.prependImpl Z hZImpl d) (c.idx j + 1)).trans
      ((BlowupSequenceData.prepend_center_succ Z hZImpl d (c.idx j)).trans
        (BlowupSequenceData.toSequenceOfBlowups_center d (c.idx j)).symm)
  show d'.toSequenceOfBlowupsAux.center j =
      ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center (c.idx j + 1)).comap
        (c.map j (le_of_lt hj) ≫ eqToHom (prepend_schemeAt_succ_2 Z hZImpl d (c.idx j)).symm)
  exact comap_eq_comap_comp_eqToHom_of_heq (prepend_schemeAt_succ_2 Z hZImpl d (c.idx j)).symm
    (c.map j (le_of_lt hj)) (d.toSequenceOfBlowupsAux.center (c.idx j))
    ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center (c.idx j + 1))
    (d'.toSequenceOfBlowupsAux.center j) hc (heq_of_eq hJImpl)

private theorem center_ne_top_of_prepend_comap_eq_top {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (_Z : X.IdealSheafData)
    (hasStrictNormalCrossingsWith_6 : IsBlowupAlongIdealSheaf (𝟙 X) _Z) (j : ℕ) (hj : j < d'.toSequenceOfBlowupsAux.length) :
    d'.toSequenceOfBlowupsAux.center j ≠ ⊤ := c.center_ne_top j hj

private theorem ne_projectionToBase_of_forall_succIndex_ne {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (htop : Z.comap φ = ⊤) (i : ℕ)
    (hi : i < (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.length)
    (hmiss : ∀ j : ℕ, j < d'.toSequenceOfBlowupsAux.length → natSuccAbove c.idx j ≠ i)
    (z : ↥((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.schemeAt i))
    (hz : z ∈ ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec i).base z := by
  have hlen : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.length = d.toSequenceOfBlowupsAux.length + 1 :=
    prepend_length_2 Z hZImpl d
  cases i with
  | zero =>
      intro heq
      have hc0 : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center 0 = Z :=
        (BlowupSequenceData.toSequenceOfBlowups_center (BlowupSequenceData.prependImpl Z hZImpl d) 0).trans
          (BlowupSequenceData.prepend_center_zero Z hZImpl d)
      have hzZ : z ∈ Z.support := by
        rw [hc0] at hz
        exact hz
      have hst : (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.objSpec 0 = 𝟙 X :=
        prepend_toSequenceOfBlowups_projectionToBase_zero Z hZImpl d
      have hb : φ.base x' ∈ Z.support := by
        rw [heq, hst]
        exact hzZ
      have hmem : x' ∈ (Z.comap φ).support :=
        AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mpr hb
      exact AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support
        (Z.comap φ) x' hmem htop
  | succ n =>
      have hn : n < d.toSequenceOfBlowupsAux.length := by omega
      have hmiss' : ∀ m : ℕ, m < d'.toSequenceOfBlowupsAux.length → c.idx m ≠ n := by
        intro m hm hmn
        exact hmiss m hm (by rw [succIndex_apply, hmn])
      have hzcImpl : z ∈ (d.toSequenceOfBlowupsAux.center n).support := by
        have hz2 := hz
        rw [prepend_center_succ_2 Z hZImpl d n] at hz2
        exact hz2
      intro heq
      refine c.omitted n hn hmiss' z hzcImpl x' ?_
      rw [← prepend_toSequenceOfBlowups_projectionToBase_succ Z hZImpl d n]
      exact heq

def sequenceOfBlowupsPullbackTo {φ : X' ⟶ X} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    SequenceOfBlowupsPullback φ d'.toSequenceOfBlowupsAux (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux where
  idx := natSuccAbove c.idx
  map := mapToPrependSuccIndex c Z hZImpl
  idx_length := succIndex_length_eq_prepend_length c Z hZImpl
  idx_lt := succIndex_lt_prepend_length c Z hZImpl
  idx_strictMono := succIndex_lt_succIndex_succ c Z hZImpl
  isPullback := isPullback_comparisonMapOfComapEqTop c Z hZImpl
  step := blowupMorphism_comp_comparisonMapOfComapEqTop c Z hZImpl
  center_comap := center_eq_comap_prepend_center_succIndex c Z hZImpl
  center_ne_top := center_ne_top_of_prepend_comap_eq_top c Z hZImpl
  omitted := ne_projectionToBase_of_forall_succIndex_ne c Z hZImpl htop

end SequenceOfBlowupsPullback

theorem IsPullbackBlowupSequence.prependImpl {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (h : IsPullbackBlowupSequence φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) (hNeInProof : Z.comap φ ≠ ⊤) :
    IsPullbackBlowupSequence φ (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux
      (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux := by
  obtain ⟨c⟩ := h.nonempty_sequenceOfBlowupsPullback
  exact (c.prependImpl Z hZImpl hZ' hNeInProof).isPullbackSequenceOfBlowups

theorem IsPullbackBlowupSequence.sequenceOfBlowupsPullbackTo {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (h : IsPullbackBlowupSequence φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    IsPullbackBlowupSequence φ d'.toSequenceOfBlowupsAux (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux := by
  obtain ⟨c⟩ := h.nonempty_sequenceOfBlowupsPullback
  exact (c.sequenceOfBlowupsPullbackTo Z hZImpl htop).isPullbackSequenceOfBlowups

private def prependMapOfLevelwise {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (Z : X.IdealSheafData) (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z)
    (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.toSequenceOfBlowupsAux.length → (d'.toSequenceOfBlowupsAux.schemeAt i ⟶ d.toSequenceOfBlowupsAux.schemeAt i)) :
    ∀ i : ℕ, i ≤ (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length →
      ((BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.schemeAt i ⟶
        (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.schemeAt i)
  | 0, _ =>
      eqToHom (SequenceOfBlowupsPullback.prepend_schemeAt_zero_2 (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (SequenceOfBlowupsPullback.prepend_schemeAt_zero_2 Z hZImpl d).symm
  | (n + 1), h =>
      eqToHom (SequenceOfBlowupsPullback.prepend_schemeAt_succ_2 (Z.comap φ) hZ' d' n) ≫
        σ n (SequenceOfBlowupsPullback.le_length_of_succ_le_prepend_length (Z.comap φ) hZ' d' n h) ≫
        eqToHom (SequenceOfBlowupsPullback.prepend_schemeAt_succ_2 Z hZImpl d n).symm

private theorem strictPrependComparisonMap_zero {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (Z : X.IdealSheafData) (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z)
    (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.toSequenceOfBlowupsAux.length → (d'.toSequenceOfBlowupsAux.schemeAt i ⟶ d.toSequenceOfBlowupsAux.schemeAt i))
    (h : 0 ≤ (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length) :
    prependMapOfLevelwise φ Z hZImpl hZ' σ 0 h = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem strictPrependComparisonMap_succ {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (Z : X.IdealSheafData) (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z)
    (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.toSequenceOfBlowupsAux.length → (d'.toSequenceOfBlowupsAux.schemeAt i ⟶ d.toSequenceOfBlowupsAux.schemeAt i)) (n : ℕ)
    (h : n + 1 ≤ (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length)
    (hn : n ≤ d'.toSequenceOfBlowupsAux.length) :
    prependMapOfLevelwise φ Z hZImpl hZ' σ (n + 1) h = σ n hn := by
  show 𝟙 (d'.toSequenceOfBlowupsAux.schemeAt n) ≫ σ n hn ≫ 𝟙 (d.toSequenceOfBlowupsAux.schemeAt n) = σ n hn
  simp

private theorem prepend_isoObjZero_hom {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.isoZero.hom = 𝟙 Y := by
  rw [BlowupSequenceData.toSequenceOfBlowups_isoObjZero, BlowupSequenceData.prepend_isoObjZero, Iso.refl_hom]

private theorem eqToHom_conj_comp_eq_comp_of_heq_id {A B P Q : Scheme.{u}} (ePImpl : P = A) (eQImpl : Q = B)
    (ψ : A ⟶ B) (I : Q ⟶ B) (J : P ⟶ A) (hI : HEq I (𝟙 B)) (hJImpl : HEq J (𝟙 A)) :
    (eqToHom ePImpl ≫ ψ ≫ eqToHom eQImpl.symm) ≫ I = J ≫ ψ := by
  subst ePImpl
  subst eQImpl
  have h1 := eq_of_heq hI
  have h2 := eq_of_heq hJImpl
  rw [h1, h2]
  simp

private theorem prepend_blowupMorphism_zero_2 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.transitionMapSucc 0 = d.toSequenceOfBlowupsAux.isoZero.hom := by
  rw [BlowupSequenceData.toSequenceOfBlowups_blowupMorphism, BlowupSequenceData.prepend_blowupMorphism_zero, BlowupSequenceData.toSequenceOfBlowups_isoObjZero]

private theorem prepend_center_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 Y) Z) (d : BlowupSequenceData Y) :
    (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center 0 = Z :=
  (BlowupSequenceData.toSequenceOfBlowups_center (BlowupSequenceData.prependImpl Z hZImpl d) 0).trans
    (BlowupSequenceData.prepend_center_zero Z hZImpl d)

private theorem isPullback_congr {P Q R S : Scheme.{u}} {f f' : P ⟶ Q} {g g' : P ⟶ R}
    {h h' : Q ⟶ S} {k k' : R ⟶ S} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f' g' h' k') : IsPullback f g h k := by
  rw [hf, hg, hh, hk]
  exact H

theorem IsStrictPullbackBlowupSeq.prependImpl {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (h : IsStrictPullbackBlowupSeq φ d'.toSequenceOfBlowupsAux d.toSequenceOfBlowupsAux) (Z : X.IdealSheafData)
    (hZImpl : IsBlowupAlongIdealSheaf (𝟙 X) Z) (hZ' : IsBlowupAlongIdealSheaf (𝟙 X') (Z.comap φ)) :
    IsStrictPullbackBlowupSeq φ (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux
      (BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux := by
  obtain ⟨hlen, σ, h0, hpb, hcen⟩ := h
  refine ⟨?_, prependMapOfLevelwise φ Z hZImpl hZ' σ, ?_, ?_, ?_⟩
  · rw [SequenceOfBlowupsPullback.prepend_length_2 (Z.comap φ) hZ' d',
      SequenceOfBlowupsPullback.prepend_length_2 Z hZImpl d, hlen]
  · exact eqToHom_conj_comp_eq_comp_of_heq_id
      (SequenceOfBlowupsPullback.prepend_schemeAt_zero_2 (Z.comap φ) hZ' d')
      (SequenceOfBlowupsPullback.prepend_schemeAt_zero_2 Z hZImpl d) φ
      ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.isoZero.hom)
      ((BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.isoZero.hom)
      (heq_of_eq (prepend_isoObjZero_hom Z hZImpl d))
      (heq_of_eq (prepend_isoObjZero_hom (Z.comap φ) hZ' d'))
  · intro i hi
    cases i with
    | zero =>
        have hz : (0 : ℕ) ≤ d'.toSequenceOfBlowupsAux.length := Nat.zero_le _
        have hsq : IsPullback (σ 0 hz) d'.toSequenceOfBlowupsAux.isoZero.hom d.toSequenceOfBlowupsAux.isoZero.hom φ :=
          (IsPullback.of_horiz_isIso ⟨h0.symm⟩).flip
        exact isPullback_congr (strictPrependComparisonMap_succ φ Z hZImpl hZ' σ 0 hi hz)
          (prepend_blowupMorphism_zero_2 (Z.comap φ) hZ' d') (prepend_blowupMorphism_zero_2 Z hZImpl d)
          (strictPrependComparisonMap_zero φ Z hZImpl hZ' σ hi.le) hsq
    | succ n =>
        have hlen' : (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length
            = d'.toSequenceOfBlowupsAux.length + 1 := SequenceOfBlowupsPullback.prepend_length_2 (Z.comap φ) hZ' d'
        have hn : n < d'.toSequenceOfBlowupsAux.length := by omega
        exact isPullback_congr (strictPrependComparisonMap_succ φ Z hZImpl hZ' σ (n + 1) hi hn)
          (SequenceOfBlowupsPullback.prepend_blowupMorphism_succ_2 (Z.comap φ) hZ' d' n)
          (SequenceOfBlowupsPullback.prepend_blowupMorphism_succ_2 Z hZImpl d n)
          (strictPrependComparisonMap_succ φ Z hZImpl hZ' σ n hi.le hn.le) (hpb n hn)
  · intro i hi
    cases i with
    | zero =>
        exact SequenceOfBlowupsPullback.comap_eq_comap_eqToHom_comp_comp_eqToHom_of_heq
          (SequenceOfBlowupsPullback.prepend_schemeAt_zero_2 (Z.comap φ) hZ' d')
          (SequenceOfBlowupsPullback.prepend_schemeAt_zero_2 Z hZImpl d).symm φ Z (Z.comap φ) rfl
          ((BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.center 0)
          ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center 0)
          (heq_of_eq (prepend_center_zero Z hZImpl d))
          (heq_of_eq (prepend_center_zero (Z.comap φ) hZ' d'))
    | succ n =>
        have hlen' : (BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.length
            = d'.toSequenceOfBlowupsAux.length + 1 := SequenceOfBlowupsPullback.prepend_length_2 (Z.comap φ) hZ' d'
        have hn : n < d'.toSequenceOfBlowupsAux.length := by omega
        exact SequenceOfBlowupsPullback.comap_eq_comap_eqToHom_comp_comp_eqToHom_of_heq
          (SequenceOfBlowupsPullback.prepend_schemeAt_succ_2 (Z.comap φ) hZ' d' n)
          (SequenceOfBlowupsPullback.prepend_schemeAt_succ_2 Z hZImpl d n).symm (σ n hn.le)
          (d.toSequenceOfBlowupsAux.center n) (d'.toSequenceOfBlowupsAux.center n) (hcen n hn)
          ((BlowupSequenceData.prependImpl (Z.comap φ) hZ' d').toSequenceOfBlowupsAux.center (n + 1))
          ((BlowupSequenceData.prependImpl Z hZImpl d).toSequenceOfBlowupsAux.center (n + 1))
          (heq_of_eq (SequenceOfBlowupsPullback.prepend_center_succ_2 Z hZImpl d n))
          (heq_of_eq (SequenceOfBlowupsPullback.prepend_center_succ_2 (Z.comap φ) hZ' d' n))

end FunctorialResolution

end
