import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.ResolutionOfSingularities.MarkedBlowupSequences.StrictNormalCrossingsRestrictToClopen
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.BlowupsOfSchemes.BlowupSequences.MapStrictTransformEqStrictTransformMap
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

structure SequenceOfBlowupsPushforward {S X : Scheme.{u}} (j : S ⟶ X) (BSImpl : SequenceOfBlowups S) (B : SequenceOfBlowups X) where
  lengthEq : BSImpl.length = B.length
  σ : ∀ i : ℕ, i ≤ B.length → (BSImpl.schemeAt i ⟶ B.schemeAt i)
  isClosedImmersion : ∀ (i : ℕ) (hi : i ≤ B.length), IsClosedImmersion (σ i hi)
  zero : σ 0 (Nat.zero_le B.length) ≫ B.isoZero.hom = BSImpl.isoZero.hom ≫ j
  square : ∀ (i : ℕ) (hi : i < B.length),
    σ (i + 1) hi ≫ B.transitionMapSucc i = BSImpl.transitionMapSucc i ≫ σ i hi.le
  center : ∀ (i : ℕ) (hi : i < B.length),
    B.center i = imageIdealSheaf (σ i hi.le) (BSImpl.center i)

private theorem ker_comp_eq_imageIdealSheaf_ker {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = imageIdealSheaf w g.ker :=
  Scheme.Hom.ker_comp g w

private theorem comap_imageIdealSheaf_of_isIso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (imageIdealSheaf f J).comap f = J := by
  rw [show imageIdealSheaf f J = J.map f from map_eq_imageIdealSheaf ..]
  exact comap_map_of_isClosedImmersion f J

private theorem exists_iso_succ_comp_blowupMorphism {X : Scheme.{u}} (B B' : SequenceOfBlowups X) (i : ℕ)
    (hi : i < B.length) (hi' : i < B'.length) (f : B.schemeAt i ≅ B'.schemeAt i)
    (hf : (B'.center i).comap f.hom = B.center i) :
    ∃ g : B.schemeAt (i + 1) ≅ B'.schemeAt (i + 1),
      g.hom ≫ B'.transitionMapSucc i = B.transitionMapSucc i ≫ f.hom := by
  have hB := B.isBlowupAlongIdealSheaf_blowupMorphism i hi
  have hB' := B'.isBlowupAlongIdealSheaf_blowupMorphism i hi'
  have cBImpl : IsLocallyGeneratedByNonZeroDivisor ((B.center i).comap (B.transitionMapSucc i)) := hB.1
  have cB' : IsLocallyGeneratedByNonZeroDivisor ((B'.center i).comap (B'.transitionMapSucc i)) := hB'.1
  have hinv : (B.center i).comap f.inv = B'.center i := by
    rw [← hf, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have c1 : IsLocallyGeneratedByNonZeroDivisor ((B'.center i).comap (B.transitionMapSucc i ≫ f.hom)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hf]
    exact cBImpl
  have c2 : IsLocallyGeneratedByNonZeroDivisor ((B.center i).comap (B'.transitionMapSucc i ≫ f.inv)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hinv]
    exact cB'
  obtain ⟨a, ha⟩ := (hB'.2 _ (B.transitionMapSucc i ≫ f.hom) c1).exists
  obtain ⟨b, hb⟩ := (hB.2 _ (B'.transitionMapSucc i ≫ f.inv) c2).exists
  have hab : a ≫ b = 𝟙 _ := by
    refine (hB.2 _ (B.transitionMapSucc i) cBImpl).unique ?_ ?_
    · rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    refine (hB'.2 _ (B'.transitionMapSucc i) cB').unique ?_ ?_
    · rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · rw [Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

private theorem comap_center_eq_of_sequenceOfBlowupsPushforward {S X : Scheme.{u}} {j : S ⟶ X}
    {BSImpl : SequenceOfBlowups S} {B B' : SequenceOfBlowups X}
    (d : SequenceOfBlowupsPushforward j BSImpl B) (d' : SequenceOfBlowupsPushforward j BSImpl B')
    (i : ℕ) (hi : i < B.length) (hi' : i < B'.length)
    (f : B.schemeAt i ≅ B'.schemeAt i) (hf : d.σ i hi.le ≫ f.hom = d'.σ i hi'.le) :
    (B'.center i).comap f.hom = B.center i := by
  rw [d'.center i hi', ← hf, imageIdealSheaf_comp, comap_imageIdealSheaf_of_isIso, d.center i hi]

namespace SequenceOfBlowupsPushforward

theorem nonempty_of_isPushforward {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {BSImpl : SequenceOfBlowups S} {B : SequenceOfBlowups X} (h : IsPushforwardBlowupSeq j BSImpl B) :
    Nonempty (SequenceOfBlowupsPushforward j BSImpl B) := by
  obtain ⟨hlen, σ, hci, h0, hstepImpl, hcent, hkerImpl⟩ := h
  refine ⟨⟨hlen, fun i hi => σ i (by omega), fun i hi => hci i _, ?_, ?_, ?_⟩⟩
  · exact h0
  · intro i hi
    exact hstepImpl i (by omega)
  · intro i hi
    exact hcent i (by omega)

theorem length_eq_length {S X : Scheme.{u}} {j : S ⟶ X}
    {BSImpl : SequenceOfBlowups S} {B B' : SequenceOfBlowups X}
    (d : SequenceOfBlowupsPushforward j BSImpl B) (d' : SequenceOfBlowupsPushforward j BSImpl B') :
    B.length = B'.length :=
  d.lengthEq ▸ d'.lengthEq

theorem isomorphicImpl_2 {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {BSImpl : SequenceOfBlowups S} {B B' : SequenceOfBlowups X}
    (d : SequenceOfBlowupsPushforward j BSImpl B) (d' : SequenceOfBlowupsPushforward j BSImpl B') :
    B.IsomorphicImpl_2 B' := by
  have hlength : B.length = B'.length := length_eq_length d d'
  have hSLImpl : BSImpl.length = B.length := d.lengthEq
  have key : ∀ n : ℕ, n ≤ B.length →
      ∃ e : ∀ i : ℕ, i ≤ n → (B.schemeAt i ≅ B'.schemeAt i),
        (∀ (i : ℕ) (hi : i ≤ n) (h1 : i ≤ B.length) (h2 : i ≤ B'.length),
            d.σ i h1 ≫ (e i hi).hom = d'.σ i h2) ∧
        ((e 0 (Nat.zero_le n)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
        (∀ (i : ℕ) (hi : i + 1 ≤ n),
            (e (i + 1) hi).hom ≫ B'.transitionMapSucc i
              = B.transitionMapSucc i ≫ (e i (Nat.le_of_succ_le hi)).hom) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨fun i hi => eqToIso (congrArg B.schemeAt (Nat.le_zero.mp hi)) ≪≫
          (B.isoZero ≪≫ B'.isoZero.symm) ≪≫
          eqToIso (congrArg B'.schemeAt (Nat.le_zero.mp hi).symm), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          obtain rfl : i = 0 := Nat.le_zero.mp hi
          have hz : d.σ 0 h1 ≫ B.isoZero.hom = d'.σ 0 h2 ≫ B'.isoZero.hom :=
            d.zero.trans d'.zero.symm
          have hgoal : d.σ 0 h1 ≫ B.isoZero.hom ≫ B'.isoZero.inv = d'.σ 0 h2 := by
            rw [← Category.assoc, hz, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          simpa using hgoal
        · simp
        · intro i hi
          exact absurd hi (Nat.not_succ_le_zero i)
    | succ n ih =>
        intro hn1
        obtain ⟨e, hσ, h0, hsq⟩ := ih (by omega)
        have hnB : n < B.length := by omega
        have hnB' : n < B'.length := by omega
        have hnS : n < BSImpl.length := by omega
        have hcen : (B'.center n).comap (e n le_rfl).hom = B.center n :=
          comap_center_eq_of_sequenceOfBlowupsPushforward d d' n hnB hnB' (e n le_rfl)
            (hσ n le_rfl hnB.le hnB'.le)
        obtain ⟨g, hg⟩ := exists_iso_succ_comp_blowupMorphism B B' n hnB hnB' (e n le_rfl) hcen
        refine ⟨fun i hi => if hinImpl : i ≤ n then e i hinImpl else
            eqToIso (congrArg B.schemeAt (by omega : i = n + 1)) ≪≫ g ≪≫
              eqToIso (congrArg B'.schemeAt (by omega : n + 1 = i)), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          by_cases hinImpl : i ≤ n
          · simp only [dif_pos hinImpl]
            exact hσ i hinImpl h1 h2
          · have hie : i = n + 1 := by omega
            subst hie
            simp only [dif_neg hinImpl, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            have hBcen : (B'.center n).comap (d'.σ n hnB'.le) = BSImpl.center n := by
              have := d'.isClosedImmersion            n hnB'.le
              rw [d'.center n hnB', show imageIdealSheaf (d'.σ n hnB'.le) (BSImpl.center n)
                  = (BSImpl.center n).map (d'.σ n hnB'.le) from map_eq_imageIdealSheaf ..,
                comap_map_of_isClosedImmersion]
            have hcart : IsLocallyGeneratedByNonZeroDivisor
                ((B'.center n).comap (BSImpl.transitionMapSucc n ≫ d'.σ n hnB'.le)) := by
              rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hBcen]
              exact (BSImpl.isBlowupAlongIdealSheaf_blowupMorphism        n hnS).1
            have hstepImpl : (d.σ (n + 1) hnB ≫ g.hom) ≫ B'.transitionMapSucc n
                = BSImpl.transitionMapSucc n ≫ d'.σ  n hnB'.le := by
              rw [Category.assoc, hg, ←     Category.assoc, d.square n hnB, Category.assoc,
                hσ n le_rfl hnB.le hnB'.le]
            exact ((B'.isBlowupAlongIdealSheaf_blowupMorphism              n hnB').2 _
              (BSImpl.transitionMapSucc n ≫ d'.σ n hnB'.le) hcart).unique hstepImpl (d'.square n hnB')
        · have hzzImpl : (0 : ℕ) ≤ n := Nat.zero_le n
          simp only [dif_pos hzzImpl]
          exact h0
        · intro i hi
          by_cases hinImpl : i + 1 ≤ n
          · have hin' : i ≤ n := Nat.le_of_succ_le hinImpl
            simp only [dif_pos hinImpl, dif_pos hin']
            exact hsq i hinImpl
          · have hien : i = n := by omega
            have hile : i ≤ n := le_of_eq hien
            subst hien
            simp only [dif_neg hinImpl, dif_pos hile, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            exact hg
  obtain ⟨e, hσ, h0, hsq⟩ := key B.length le_rfl
  refine ⟨hlength, e, h0, ?_, ?_⟩
  · intro i hi
    exact hsq i hi
  · intro i hi
    exact comap_center_eq_of_sequenceOfBlowupsPushforward d d' i hi (by omega) (e i hi.le)
      (hσ i hi.le hi.le (by omega))

end SequenceOfBlowupsPushforward

theorem IsPushforwardBlowupSeq.isomorphicImpl_3 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {BSImpl : SequenceOfBlowups S} {B B' : SequenceOfBlowups X}
    (h : IsPushforwardBlowupSeq j BSImpl B) (h' : IsPushforwardBlowupSeq j BSImpl B') :
    B.IsomorphicImpl_2 B' := by
  obtain ⟨d⟩ := SequenceOfBlowupsPushforward.nonempty_of_isPushforward j h
  obtain ⟨d'⟩ := SequenceOfBlowupsPushforward.nonempty_of_isPushforward j h'
  exact d.isomorphicImpl_2 d'

end FunctorialResolution
