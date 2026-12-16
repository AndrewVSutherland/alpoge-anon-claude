import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.BlowupsOfSchemes.BlowupSequences.IdealSheafFlatComapInjective
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

variable {W Y : Scheme.{u}}

private theorem algebraicGeometryFlat {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Flat h) : AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq.flip hh

private theorem algebraicGeometrySurjective {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Surjective h) : AlgebraicGeometry.Surjective p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) sq.flip hh

theorem flat_and_surjective_of_isPullback_blowupMorphism (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] (t : SequenceOfBlowups W) (s : SequenceOfBlowups Y) (L : ℕ)
    (γ : ∀ i : ℕ, i ≤ L → (t.schemeAt i ⟶ s.schemeAt i))
    (hzeroImpl : γ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (hsq : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (γ (i + 1) hi) (t.transitionMapSucc i) (s.transitionMapSucc i) (γ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L,
      AlgebraicGeometry.Flat (γ i hi) ∧ AlgebraicGeometry.Surjective (γ i hi) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have sq0Impl : IsPullback (γ 0 hi) t.isoZero.hom s.isoZero.hom g :=
      (IsPullback.of_horiz_isIso (CommSq.mk hzeroImpl.symm)).flip
    exact ⟨algebraicGeometryFlat sq0Impl inferInstance, algebraicGeometrySurjective sq0Impl inferInstance⟩
  | succ n ih =>
    intro hi
    have hn : n < L := hi
    obtain ⟨hf, hs⟩ := ih hn.le
    exact ⟨algebraicGeometryFlat (hsq n hn) hf, algebraicGeometrySurjective (hsq n hn) hs⟩

structure CompatibleBaseIsoAt (t₁ t₂ : SequenceOfBlowups W) (s₁ s₂ : SequenceOfBlowups Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)) (i : ℕ) where
  iso : s₁.schemeAt i ≅ s₂.schemeAt i
  compat : ∀ hi : i ≤ L, γ₁ i hi ≫ iso.hom = (φ i hi).hom ≫ γ₂ i hi

structure BlowupDescentData (g : W ⟶ Y) (t₁ t₂ : SequenceOfBlowups W) (s₁ s₂ : SequenceOfBlowups Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)) : Prop where
  isBlowupAlongIdealSheafTransition_4 : ∀ i : ℕ, i < L → IsBlowupAlongIdealSheaf (s₁.transitionMapSucc i) (s₁.center i)
  isBlowupAlongIdealSheafTransition : ∀ i : ℕ, i < L → IsBlowupAlongIdealSheaf (s₂.transitionMapSucc i) (s₂.center i)
  hCenterIdentity : ∀ i : ℕ, ∀ hi : i < L, t₁.center i = (s₁.center i).comap (γ₁ i hi.le)
  hCenterIdentity_2 : ∀ i : ℕ, ∀ hi : i < L, t₂.center i = (s₂.center i).comap (γ₂ i hi.le)
  hAlgebraicGeometryBound_2 : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Flat (γ₁ i hi)
  naturalInProof_30 : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₁ (i + 1) hi) (t₁.transitionMapSucc i) (s₁.transitionMapSucc i) (γ₁ i hi.le)
  naturalInProof_33 : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₂ (i + 1) hi) (t₂.transitionMapSucc i) (s₂.transitionMapSucc i) (γ₂ i hi.le)
  hZeroLeEqIsoZero_3 : γ₁ 0 (Nat.zero_le _) ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g
  hZeroLeEqIsoZero : γ₂ 0 (Nat.zero_le _) ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g
  hAlgebraicGeometryBound : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (γ₁ i hi)
  isBlowupAlongIdealSheafTransition_5 : ∀ i : ℕ, i < L → IsBlowupAlongIdealSheaf (t₁.transitionMapSucc i) (t₁.center i)
  hCenterIdentity_3 : ∀ i : ℕ, ∀ hi : i < L, (t₂.center i).comap (φ i hi.le).hom = t₁.center i
  hZeroLeEqIsoZero_2 : (φ 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom
  naturalInProof_32 : ∀ i : ℕ, ∀ hi : i < L,
    (φ (i + 1) hi).hom ≫ t₂.transitionMapSucc i = t₁.transitionMapSucc i ≫ (φ i hi.le).hom

theorem comp_isoObjZero_trans_symm_eq {g : W ⟶ Y} {t₁ t₂ : SequenceOfBlowups W} {s₁ s₂ : SequenceOfBlowups Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)}
    (hd : BlowupDescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    ∀ hi : (0 : ℕ) ≤ L,
      γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom = (φ 0 hi).hom ≫ γ₂ 0 hi := by
  intro hi
  have h1 : γ₁ 0 hi ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g := hd.hZeroLeEqIsoZero_3
  have h2 : γ₂ 0 hi ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g := hd.hZeroLeEqIsoZero
  have h3 : (φ 0 hi).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom := hd.hZeroLeEqIsoZero_2
  have key : (γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom) ≫ s₂.isoZero.hom
      = ((φ 0 hi).hom ≫ γ₂ 0 hi) ≫ s₂.isoZero.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h1, h2, ← Category.assoc, h3]
  exact (cancel_mono s₂.isoZero.hom).mp key

def compatibleBaseIsoAt {g : W ⟶ Y} {t₁ t₂ : SequenceOfBlowups W} {s₁ s₂ : SequenceOfBlowups Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)}
    (hd : BlowupDescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    CompatibleBaseIsoAt t₁ t₂ s₁ s₂ L γ₁ γ₂ φ 0 where
  iso := s₁.isoZero ≪≫ s₂.isoZero.symm
  compat := comp_isoObjZero_trans_symm_eq hd

theorem CompatibleBaseIsoAt.centerIdentity_2 {g : W ⟶ Y} {t₁ t₂ : SequenceOfBlowups W} {s₁ s₂ : SequenceOfBlowups Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)}
    (hd : BlowupDescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : CompatibleBaseIsoAt t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    (s₂.center i).comap st.iso.hom = s₁.center i := by
  have := hd.hAlgebraicGeometryBound_2 i hi.le
  have := hd.hAlgebraicGeometryBound i hi.le
  refine FlatDescentIdealSheaf.eq_of_comap_eq (γ₁ i hi.le) _ _ ?_
  rw [← Scheme.IdealSheafData.comap_comp, st.compat hi.le, Scheme.IdealSheafData.comap_comp,
    ← hd.hCenterIdentity_2 i hi, hd.hCenterIdentity_3 i hi]
  exact hd.hCenterIdentity i hi

theorem CompatibleBaseIsoAt.transitionMapSuccIdentity_2 {g : W ⟶ Y} {t₁ t₂ : SequenceOfBlowups W} {s₁ s₂ : SequenceOfBlowups Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)}
    (hd : BlowupDescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : CompatibleBaseIsoAt t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    ∃ e : s₁.schemeAt (i + 1) ≅ s₂.schemeAt (i + 1),
      e.hom ≫ s₂.transitionMapSucc i ≫ st.iso.inv = s₁.transitionMapSucc i := by
  have h2 := (hd.isBlowupAlongIdealSheafTransition i hi).comp_iso_hom st.iso.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rw [CompatibleBaseIsoAt.centerIdentity_2 hd hi st] at h2
  exact (hd.isBlowupAlongIdealSheafTransition_4 i hi).exists_iso h2

theorem CompatibleBaseIsoAt.transitionMapSuccIdentity {t₁ t₂ : SequenceOfBlowups W} {s₁ s₂ : SequenceOfBlowups Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)}
    {i : ℕ} (st : CompatibleBaseIsoAt t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i)
    (e : s₁.schemeAt (i + 1) ≅ s₂.schemeAt (i + 1))
    (he : e.hom ≫ s₂.transitionMapSucc i ≫ st.iso.inv = s₁.transitionMapSucc i) :
    e.hom ≫ s₂.transitionMapSucc i = s₁.transitionMapSucc i ≫ st.iso.hom := by
  rw [← he]
  simp

private def isoFamilyOfZero {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) (i : ℕ) (hi : i ≤ 0) : A i ≅ B i :=
  Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j)) (Nat.le_zero.mp hi)) x

private theorem isoFamilyOfZero_zero {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) {hi : (0 : ℕ) ≤ 0} :
    isoFamilyOfZero x 0 hi = x := rfl

private def extendIsoFamilySucc {A B : ℕ → Scheme.{u}} (N : ℕ) (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i))
    (x : A (N + 1) ≅ B (N + 1)) (i : ℕ) (hi : i ≤ N + 1) : A i ≅ B i :=
  if h : i ≤ N then e i h
  else Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j))
    (Nat.le_antisymm hi (Nat.not_le.mp h))) x

private theorem extendIsoFamilySucc_of_le {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {i : ℕ} {hi : i ≤ N + 1}
    (h : i ≤ N) : extendIsoFamilySucc N e x i hi = e i h := dif_pos h

private theorem extendIsoFamilySucc_self {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {hi : N + 1 ≤ N + 1} :
    extendIsoFamilySucc N e x (N + 1) hi = x := dif_neg (Nat.not_succ_le_self N)

private theorem exists_compatible_isos_of_le {g : W ⟶ Y} {t₁ t₂ : SequenceOfBlowups W} {s₁ s₂ : SequenceOfBlowups Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)}
    (hd : BlowupDescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) (N : ℕ) :
    ∀ hN : N ≤ L, ∃ e : ∀ i : ℕ, i ≤ N → (s₁.schemeAt i ≅ s₂.schemeAt i),
      ((e 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < N,
        (e (i + 1) hi).hom ≫ s₂.transitionMapSucc i = s₁.transitionMapSucc i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i ≤ N,
        γ₁ i (hi.trans hN) ≫ (e i hi).hom
          = (φ i (hi.trans hN)).hom ≫ γ₂ i (hi.trans hN)) := by
  induction N with
  | zero =>
    intro hN
    refine ⟨isoFamilyOfZero (A := fun i : ℕ => s₁.schemeAt i) (B := fun i : ℕ => s₂.schemeAt i)
      (s₁.isoZero ≪≫ s₂.isoZero.symm), ?_, ?_, ?_⟩
    · rw [isoFamilyOfZero_zero]
      simp
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [isoFamilyOfZero_zero]
      exact comp_isoObjZero_trans_symm_eq hd (hi.trans hN)
  | succ N ih =>
    intro hN
    have hNlt : N < L := hN
    obtain ⟨e, h0, hsqe, hc⟩ := ih hNlt.le
    have hstN : γ₁ N hNlt.le ≫ (e N (Nat.le_refl N)).hom
        = (φ N hNlt.le).hom ≫ γ₂ N hNlt.le := hc N (Nat.le_refl N)
    let st : CompatibleBaseIsoAt t₁ t₂ s₁ s₂ L γ₁ γ₂ φ N :=
      { iso := e N (Nat.le_refl N)
        compat := fun _ => hstN }
    obtain ⟨x, hx⟩ := CompatibleBaseIsoAt.transitionMapSuccIdentity_2 hd hNlt st
    have hxsq : x.hom ≫ s₂.transitionMapSucc N = s₁.transitionMapSucc N ≫ (e N (Nat.le_refl N)).hom :=
      CompatibleBaseIsoAt.transitionMapSuccIdentity st x hx
    refine ⟨extendIsoFamilySucc (A := fun i : ℕ => s₁.schemeAt i) (B := fun i : ℕ => s₂.schemeAt i) N e x,
      ?_, ?_, ?_⟩
    · rw [extendIsoFamilySucc_of_le N e x (Nat.zero_le N)]
      exact h0
    · intro i hi
      rcases Nat.lt_or_ge i N with h | h
      · rw [extendIsoFamilySucc_of_le N e x (Nat.succ_le_of_lt h), extendIsoFamilySucc_of_le N e x h.le]
        exact hsqe i h
      · obtain rfl : i = N := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) h
        rw [extendIsoFamilySucc_self, extendIsoFamilySucc_of_le _ _ _ (Nat.le_refl _)]
        exact hxsq
    · intro i hi
      rcases Nat.lt_or_ge i (N + 1) with h | h
      · have hiN : i ≤ N := Nat.lt_succ_iff.mp h
        rw [extendIsoFamilySucc_of_le N e x hiN]
        exact hc i hiN
      · obtain rfl : i = N + 1 := Nat.le_antisymm hi h
        rw [extendIsoFamilySucc_self]
        have ha : (γ₁ (N + 1) hNlt ≫ x.hom) ≫ s₂.transitionMapSucc N
            = t₁.transitionMapSucc N ≫ (φ N hNlt.le).hom ≫ γ₂ N hNlt.le := by
          rw [Category.assoc, hxsq, ← Category.assoc, (hd.naturalInProof_30 N hNlt).w,
            Category.assoc, hstN]
        have hb : ((φ (N + 1) hNlt).hom ≫ γ₂ (N + 1) hNlt) ≫ s₂.transitionMapSucc N
            = t₁.transitionMapSucc N ≫ (φ N hNlt.le).hom ≫ γ₂ N hNlt.le := by
          rw [Category.assoc, (hd.naturalInProof_33 N hNlt).w, ← Category.assoc,
            hd.naturalInProof_32 N hNlt, Category.assoc]
        have hideImpl : (s₂.center N).comap
            (t₁.transitionMapSucc N ≫ (φ N hNlt.le).hom ≫ γ₂ N hNlt.le)
            = (t₁.center N).comap (t₁.transitionMapSucc N) := by
          rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
            ← hd.hCenterIdentity_2 N hNlt, hd.hCenterIdentity_3 N hNlt]
        have hcart : IsLocallyGeneratedByNonZeroDivisor ((s₂.center N).comap
            (t₁.transitionMapSucc N ≫ (φ N hNlt.le).hom ≫ γ₂ N hNlt.le)) := by
          rw [hideImpl]
          exact (hd.isBlowupAlongIdealSheafTransition_5 N hNlt).1
        exact (hd.isBlowupAlongIdealSheafTransition N hNlt).hom_ext_of_comp_eq hcart ha hb

theorem IsStrictPullbackBlowupSeq.sizeBound {g : W ⟶ Y} [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] {t₁ t₂ : SequenceOfBlowups W} {s₁ s₂ : SequenceOfBlowups Y}
    (h₁ : IsStrictPullbackBlowupSeq g t₁ s₁) (h₂ : IsStrictPullbackBlowupSeq g t₂ s₂)
    (he : t₁.IsomorphicImpl_2 t₂) : s₁.IsomorphicImpl_2 s₂ := by
  obtain ⟨hEraseIdxEqSub_2, σ₁, hIsoZero_2, hIsoZero_4, hIsoZero_3⟩ := h₁
  obtain ⟨hEraseIdxEqSub, σ₂, hIsoZero, hIsoZero_5, hIsoZero_6⟩ := h₂
  obtain ⟨hlent, φ, hConstantCoeffEqZero, hHlent, hφc⟩ := he
  have hfsImpl := flat_and_surjective_of_isPullback_blowupMorphism g t₁ s₁ t₁.length σ₁ hIsoZero_2 hIsoZero_4
  have hd : BlowupDescentData g t₁ t₂ s₁ s₂ t₁.length σ₁
      (fun i hi => σ₂ i (le_of_le_of_eq hi hlent)) φ := by
    refine ⟨fun i hi => s₁.isBlowupAlongIdealSheaf_blowupMorphism i (by omega),
      fun i hi => s₂.isBlowupAlongIdealSheaf_blowupMorphism i (by omega),
      hIsoZero_3, fun i hi => hIsoZero_6 i (by omega),
      fun i hi => (hfsImpl i hi).1, hIsoZero_4, fun i hi => hIsoZero_5 i (by omega),
      hIsoZero_2, hIsoZero, fun i hi => (hfsImpl i hi).2,
      fun i hi => t₁.isBlowupAlongIdealSheaf_blowupMorphism i hi, hφc, hConstantCoeffEqZero, hHlent⟩
  obtain ⟨e, h0, hsqe, hc⟩ := exists_compatible_isos_of_le hd t₁.length (Nat.le_refl _)
  refine ⟨by omega, fun i hi => e i (by omega), h0, ?_, ?_⟩
  · intro i hi
    exact hsqe i (by omega)
  · intro i hi
    have hiTImpl : i < t₁.length := by omega
    exact CompatibleBaseIsoAt.centerIdentity_2 hd hiTImpl
      { iso := e i hiTImpl.le, compat := fun _ => hc i hiTImpl.le }

end FunctorialResolution

end
