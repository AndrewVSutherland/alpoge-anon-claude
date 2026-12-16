import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupBasic
import R.BlowupsOfSchemes.BlowupSequences.BlowupExistence
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.StrictTransformFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.ComapMapEqSelfOfIsPullback
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.BlowupsOfSchemes.BlowupSequences.KernelFlatBaseChange
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace FunctorialResolution

private theorem algebraicGeometryFlat {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : AlgebraicGeometry.Flat d) :
    AlgebraicGeometry.Flat a := by
  have := hd
  have : AlgebraicGeometry.Flat (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

private theorem isClosedImmersion_of_isPullback {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : IsClosedImmersion d) : IsClosedImmersion a := by
  have := hd
  have : IsClosedImmersion (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

theorem comp_projectionToBase_of_comp_blowupMorphism {S X : Scheme.{u}} (s : SequenceOfBlowups S) (t : SequenceOfBlowups X)
    (L : ℕ) (j : S ⟶ X) (σ : ∀ i : ℕ, i ≤ L → (s.schemeAt i ⟶ t.schemeAt i))
    (hzeroImpl : σ 0 (Nat.zero_le _) ≫ t.isoZero.hom = s.isoZero.hom ≫ j)
    (hstepImpl : ∀ i : ℕ, ∀ hi : i < L,
      σ (i + 1) hi ≫ t.transitionMapSucc i = s.transitionMapSucc i ≫ σ i hi.le) :
    ∀ b : ℕ, ∀ hb : b ≤ L, σ b hb ≫ t.objSpec b = s.objSpec b ≫ j := by
  intro b
  induction b with
  | zero =>
    intro hb
    rw [SequenceOfBlowups.projectionToBase_zero, SequenceOfBlowups.projectionToBase_zero]
    exact hzeroImpl
  | succ n ih =>
    intro hb
    have hn : n < L := hb
    have h1 := hstepImpl n hn
    rw [SequenceOfBlowups.projectionToBase_succ, SequenceOfBlowups.projectionToBase_succ, ← Category.assoc, h1,
      Category.assoc, ih hn.le, Category.assoc]

namespace IsPushforwardBlowupSeq

theorem of_flat_isPullback {S X S' X' : Scheme.{u}}
    (j : S ⟶ X) (j' : S' ⟶ X') (g : X' ⟶ X) (p : S' ⟶ S)
    [IsClosedImmersion j] [IsClosedImmersion j'] [AlgebraicGeometry.Flat g]
    (hsq : IsPullback j' p g j)
    (s : SequenceOfBlowups S) (t : SequenceOfBlowups X) (s' : SequenceOfBlowups S') (t' : SequenceOfBlowups X')
    (hnoeth : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.schemeAt i))
    (hnoeth' : ∀ i : ℕ, i ≤ t'.length → IsLocallyNoetherian (t'.schemeAt i))
    (hpushImpl : IsPushforwardBlowupSeq j s t)
    (hs' : IsStrictPullbackBlowupSeq p s' s)
    (ht' : IsStrictPullbackBlowupSeq g t' t) :
    IsPushforwardBlowupSeq j' s' t' := by
  obtain ⟨hlen1, σ, hDtopHgrsm, algebraMapInProof_146, hHpush, hHpush_3, hHpush_2⟩ := hpushImpl
  obtain ⟨hlen2, τ, inlInProof_57, hMon_2, hHsInProof_13⟩ := hs'
  obtain ⟨hlen3, ρ, kInProof, hHt_3, hHt_2⟩ := ht'
  have hA : ∀ i : ℕ, i ≤ s'.length → i ≤ s.length := fun i hi => by omega
  have hB : ∀ i : ℕ, i ≤ s'.length → i ≤ t'.length := fun i hi => by omega
  have Pt := isPullback_projectionToBase_of_isPullback_blowupMorphism g t' t t'.length ρ kInProof hHt_3
  have Ps := isPullback_projectionToBase_of_isPullback_blowupMorphism p s' s s'.length τ inlInProof_57 hMon_2
  have ballInProof_13 := comp_projectionToBase_of_comp_blowupMorphism s t s.length j σ algebraMapInProof_146 hHpush
  have hAlgebraicGeometryIdentity_7 : ∀ i : ℕ, ∀ hi : i ≤ t'.length, AlgebraicGeometry.Flat (ρ i hi) := fun i hi =>
    algebraicGeometryFlat (Pt i hi) inferInstance
  have hw : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      (τ i hi ≫ σ i (hA i hi)) ≫ t.objSpec i = (s'.objSpec i ≫ j') ≫ g := by
    intro i hi
    rw [Category.assoc, ballInProof_13 i (hA i hi), ← Category.assoc, (Ps i hi).w, Category.assoc,
      ← hsq.w, Category.assoc]
  obtain ⟨σ', hCardEqBy_32, actInProof_37⟩ :
      ∃ σ' : ∀ i : ℕ, i ≤ s'.length → (s'.schemeAt i ⟶ t'.schemeAt i),
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ ρ i (hB i hi) = τ i hi ≫ σ i (hA i hi)) ∧
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ t'.objSpec i = s'.objSpec i ≫ j') :=
    ⟨fun i hi => (Pt i (hB i hi)).lift (τ i hi ≫ σ i (hA i hi)) (s'.objSpec i ≫ j') (hw i hi),
      fun i hi => (Pt i (hB i hi)).lift_fst _ _ (hw i hi),
      fun i hi => (Pt i (hB i hi)).lift_snd _ _ (hw i hi)⟩
  have Psq : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      IsPullback (σ' i hi) (τ i hi) (ρ i (hB i hi)) (σ i (hA i hi)) := by
    intro i hi
    refine IsPullback.of_right ?_ (hCardEqBy_32 i hi) (Pt i (hB i hi)).flip
    rw [actInProof_37 i hi, ballInProof_13 i (hA i hi)]
    exact ((Ps i hi).flip).paste_horiz hsq
  have hci' : ∀ i : ℕ, ∀ hi : i ≤ s'.length, IsClosedImmersion (σ' i hi) := fun i hi =>
    isClosedImmersion_of_isPullback (Psq i hi) (hDtopHgrsm i (hA i hi))
  have hzero' : σ' 0 (Nat.zero_le _) ≫ t'.isoZero.hom = s'.isoZero.hom ≫ j' := by
    have h := actInProof_37 0 (Nat.zero_le _)
    rwa [SequenceOfBlowups.projectionToBase_zero, SequenceOfBlowups.projectionToBase_zero] at h
  have hstep' : ∀ i : ℕ, ∀ hi : i < s'.length,
      σ' (i + 1) hi ≫ t'.transitionMapSucc i = s'.transitionMapSucc i ≫ σ' i hi.le := by
    intro i hi
    have hitImpl : i < t'.length := by omega
    have his : i < s.length := by omega
    refine (Pt i (hB i hi.le)).hom_ext ?_ ?_
    · simp only [Category.assoc]
      rw [← (hHt_3 i hitImpl).w, hCardEqBy_32 i hi.le, ← Category.assoc, hCardEqBy_32 (i + 1) hi,
        Category.assoc, hHpush i his, ← Category.assoc, (hMon_2 i hi).w, Category.assoc]
    · simp only [Category.assoc]
      rw [← SequenceOfBlowups.projectionToBase_succ, actInProof_37 (i + 1) hi, actInProof_37 i hi.le,
        SequenceOfBlowups.projectionToBase_succ, Category.assoc]
  have hcen' : ∀ i : ℕ, ∀ hi : i < s'.length,
      t'.center i = imageIdealSheaf (σ' i hi.le) (s'.center i) := by
    intro i hi
    have hitImpl : i < t'.length := by omega
    have his : i < s.length := by omega
    have := hDtopHgrsm i (hA i hi.le)
    have : QuasiCompact (σ i (hA i hi.le)) := inferInstance
    have := hAlgebraicGeometryIdentity_7 i (hB i hi.le)
    rw [hHt_2 i hitImpl, hHsInProof_13 i hi, hHpush_3 i his, ← map_eq_imageIdealSheaf, ← map_eq_imageIdealSheaf]
    exact comap_map_eq_map_comap_of_isPullback (Psq i hi.le).flip (s.center i)
  have hkerImpl_2 : ∀ i : ℕ, ∀ hi : i < s'.length,
      (σ' (i + 1) hi).ker =
        strictTransform (t'.transitionMapSucc i) (t'.center i) (σ' i hi.le).ker := by
    intro i hi
    have hitImpl : i < t'.length := by omega
    have his : i < s.length := by omega
    have hitt : i < t.length := by omega
    have := hDtopHgrsm i (hA i hi.le)
    have := hDtopHgrsm (i + 1) (hA (i + 1) hi)
    have := hci' i hi.le
    have := hci' (i + 1) hi
    have := hAlgebraicGeometryIdentity_7 i (hB i hi.le)
    have := hAlgebraicGeometryIdentity_7 (i + 1) (hB (i + 1) hi)
    have : IsLocallyNoetherian (t.schemeAt (i + 1)) := hnoeth (i + 1) (by omega)
    have : IsLocallyNoetherian (t'.schemeAt (i + 1)) := hnoeth' (i + 1) (by omega)
    rw [ker_eq_comap_ker_of_isPullback_of_flat (Psq (i + 1) hi).flip,
      ker_eq_comap_ker_of_isPullback_of_flat (Psq i hi.le).flip, hHpush_2 i his, hHt_2 i hitImpl]
    exact comap_strictTransform_of_flat_of_isLocallyNoetherian (t.transitionMapSucc i)
      (ρ i (hB i hi.le)) (t'.transitionMapSucc i) (ρ (i + 1) (hB (i + 1) hi)) (hHt_3 i hitImpl)
      (t.center i) (σ i (hA i hi.le)).ker (t.isBlowupAlongIdealSheaf_blowupMorphism i hitt)
  have hlen : s'.length = t'.length := by omega
  exact And.intro hlen (Exists.intro σ' ⟨hci', hzero', hstep', hcen', hkerImpl_2⟩)

end IsPushforwardBlowupSeq

end FunctorialResolution
