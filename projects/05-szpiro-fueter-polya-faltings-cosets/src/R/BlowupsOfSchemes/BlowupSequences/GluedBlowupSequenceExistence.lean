import Mathlib
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceRelations
import R.BlowupsOfSchemes.AffineSpaceCharts.AffineResolutionRule
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatBaseChange
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceDescentDatum
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceFlatDescent
import R.BlowupsOfSchemes.BlowupSequences.PullbackBlowupSequenceComposition
import R.BlowupsOfSchemes.BlowupSequences.DisjointUnionOfOpens
import R.BlowupsOfSchemes.BlowupSequences.DisjointUnionOfOpensPullback
import R.BlowupsOfSchemes.BlowupSequences.SequenceIsomorphism
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace FunctorialResolution

private theorem exists_isStrictPullback_of_pullback_cover {Y W V : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (r : V ⟶ pullback g g) [AlgebraicGeometry.Flat r]
    [AlgebraicGeometry.Surjective r] (t : SequenceOfBlowups W) (u : SequenceOfBlowups V)
    (h1 : IsStrictPullbackBlowupSeq (r ≫ pullback.fst g g) u t)
    (h2 : IsStrictPullbackBlowupSeq (r ≫ pullback.snd g g) u t) :
    ∃ B : SequenceOfBlowups Y, IsStrictPullbackBlowupSeq g t B := by
  have hA : IsStrictPullbackBlowupSeq (pullback.fst g g) (t.baseChangeImpl_2 (pullback.fst g g)) t :=
    isStrictPullbackSequenceOfBlowups_baseChange t (pullback.fst g g)
  have hC : IsStrictPullbackBlowupSeq (pullback.snd g g) (t.baseChangeImpl_2 (pullback.snd g g)) t :=
    isStrictPullbackSequenceOfBlowups_baseChange t (pullback.snd g g)
  have hAr : IsStrictPullbackBlowupSeq r ((t.baseChangeImpl_2 (pullback.fst g g)).baseChangeImpl_2 r)
      (t.baseChangeImpl_2 (pullback.fst g g)) :=
    isStrictPullbackSequenceOfBlowups_baseChange (t.baseChangeImpl_2 (pullback.fst g g)) r
  have hCr : IsStrictPullbackBlowupSeq r ((t.baseChangeImpl_2 (pullback.snd g g)).baseChangeImpl_2 r)
      (t.baseChangeImpl_2 (pullback.snd g g)) :=
    isStrictPullbackSequenceOfBlowups_baseChange (t.baseChangeImpl_2 (pullback.snd g g)) r
  have e1 : u.IsomorphicImpl_2 ((t.baseChangeImpl_2 (pullback.fst g g)).baseChangeImpl_2 r) :=
    h1.isomorphicImpl (hAr.comp hA)
  have e2 : u.IsomorphicImpl_2 ((t.baseChangeImpl_2 (pullback.snd g g)).baseChangeImpl_2 r) :=
    h2.isomorphicImpl (hCr.comp hC)
  exact exists_isStrictPullback_of_isomorphic_baseChange g t
    (IsStrictPullbackBlowupSeq.sizeBound hAr hCr (e1.symm.trans e2))

private theorem isStrictPullback_of_comp_flat_surjective {X X' V : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (α : V ⟶ X') [AlgebraicGeometry.Flat α]
    [AlgebraicGeometry.Surjective α] (s : SequenceOfBlowups X') (B : SequenceOfBlowups X) (u : SequenceOfBlowups V)
    (h1 : IsStrictPullbackBlowupSeq α u s) (h2 : IsStrictPullbackBlowupSeq (α ≫ φ) u B) :
    IsStrictPullbackBlowupSeq φ s B := by
  have hbc : IsStrictPullbackBlowupSeq φ (B.baseChangeImpl_2 φ) B := isStrictPullbackSequenceOfBlowups_baseChange B φ
  have hIsStrictPullbackBlowupSeqIdentity : IsStrictPullbackBlowupSeq α ((B.baseChangeImpl_2 φ).baseChangeImpl_2 α) (B.baseChangeImpl_2 φ) :=
    isStrictPullbackSequenceOfBlowups_baseChange (B.baseChangeImpl_2 φ) α
  have e : u.IsomorphicImpl_2 ((B.baseChangeImpl_2 φ).baseChangeImpl_2 α) := h2.isomorphicImpl (hIsStrictPullbackBlowupSeqIdentity.comp hbc)
  exact hbc.of_isomorphic_pullback (IsStrictPullbackBlowupSeq.sizeBound h1 hIsStrictPullbackBlowupSeqIdentity e).symm

theorem existsGluedBlowupSequence_of_center_ne_top (R : AffineResolutionRule.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (R k Y p).length → (R k Y p).center i ≠ ⊤) :
    ExistsGluedBlowupSequence R := by
  intro hcover k hk hk0Impl Y p hpft hpqc hpred
  have : AlgebraicGeometry.IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨ι, hι, U, hUaff, hUtop⟩ := exists_finite_affine_cover Y
  have : AlgebraicGeometry.IsAffine (sigmaOpensImpl Y U) := isAffine_sigmaOpens Y U hUaff
  have : CompactSpace ↥(sigmaOpensImpl Y U) := inferInstance
  have : AlgebraicGeometry.Surjective (sigmaOpensDesc Y U) :=
    surjective_sigmaOpensDesc Y U hUtop
  obtain ⟨V, sV, r, hVaff, hVred, hsft, hsqc, hretImpl, hrsurj, hrq⟩ :=
    exists_affine_etale_cover_pullback_sigmaOpensDesc Y p U hUaff (sigmaOpensImpl Y U)
      (sigmaOpensDesc Y U ≫ p) (sigmaOpensDesc Y U) rfl
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.fst (sigmaOpensDesc Y U) (sigmaOpensDesc Y U)) :=
    etale_comp_fst_pullback_sigmaOpensDesc Y U (sigmaOpensImpl Y U) (sigmaOpensDesc Y U) V r
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.snd (sigmaOpensDesc Y U) (sigmaOpensDesc Y U)) :=
    etale_comp_snd_pullback_sigmaOpensDesc Y U (sigmaOpensImpl Y U) (sigmaOpensDesc Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.fst (sigmaOpensDesc Y U) (sigmaOpensDesc Y U)) :=
    surjective_comp_fst_pullback_sigmaOpensDesc Y U hUtop (sigmaOpensImpl Y U)
      (sigmaOpensDesc Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.snd (sigmaOpensDesc Y U) (sigmaOpensDesc Y U)) :=
    surjective_comp_snd_pullback_sigmaOpensDesc Y U (sigmaOpensImpl Y U)
      (sigmaOpensDesc Y U) V r
  have hq1Impl : (r ≫ pullback.fst (sigmaOpensDesc Y U) (sigmaOpensDesc Y U)) ≫
      (sigmaOpensDesc Y U ≫ p) = sV := by
    rw [Category.assoc]
    exact hrq
  have hq2Impl : (r ≫ pullback.snd (sigmaOpensDesc Y U) (sigmaOpensDesc Y U)) ≫
      (sigmaOpensDesc Y U ≫ p) = sV := by
    have h := comp_fst_comp_eq_comp_snd_comp_sigmaOpensDesc Y U (sigmaOpensImpl Y U)
      (sigmaOpensDesc Y U) V r
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3]
    exact hrq
  have ht1Impl := hcover k (sigmaOpensImpl Y U) V (sigmaOpensDesc Y U ≫ p) sV
    (r ≫ pullback.fst (sigmaOpensDesc Y U) (sigmaOpensDesc Y U)) hq1Impl
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have ht2Impl := hcover k (sigmaOpensImpl Y U) V (sigmaOpensDesc Y U ≫ p) sV
    (r ≫ pullback.snd (sigmaOpensDesc Y U) (sigmaOpensDesc Y U)) hq2Impl
    (fun y => AlgebraicGeometry.Surjective.surj y)
  obtain ⟨B, hB⟩ := exists_isStrictPullback_of_pullback_cover (sigmaOpensDesc Y U) r
    (R k (sigmaOpensImpl Y U) (sigmaOpensDesc Y U ≫ p)) (R k V sV) ht1Impl ht2Impl
  refine ⟨B, hB.center_ne_top_of_forall_center_ne_top
    (fun i hi => hR k (sigmaOpensImpl Y U) (sigmaOpensDesc Y U ≫ p) i hi), ?_⟩
  intro W' q' pullbackInProof affineCoverInProof_2 affineCoverInProof hAlgebraicGeometryEqIsAffineSigma φ pullbackInProof_2 hAevalIdentity_17 pullbackInProof_3
  have : AlgebraicGeometry.Surjective φ := ⟨pullbackInProof_3⟩
  obtain ⟨V', sV', r', hAlgebraicGeometryIdentity, hSV_2, hSV_6, hSV_7, hSV_3, hSV_5, hSV_4⟩ :=
    exists_affine_etale_cover_pullback_sigmaOpensDesc Y p U hUaff W' q' φ hAevalIdentity_17
  have : AlgebraicGeometry.Etale (r' ≫ pullback.fst φ (sigmaOpensDesc Y U)) :=
    etale_comp_fst_pullback_sigmaOpensDesc Y U W' φ V' r'
  have : AlgebraicGeometry.Etale (r' ≫ pullback.snd φ (sigmaOpensDesc Y U)) :=
    etale_comp_snd_pullback_sigmaOpensDesc Y U W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.fst φ (sigmaOpensDesc Y U)) :=
    surjective_comp_fst_pullback_sigmaOpensDesc Y U hUtop W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.snd φ (sigmaOpensDesc Y U)) :=
    surjective_comp_snd_pullback_sigmaOpensDesc Y U W' φ V' r'
  have hα : (r' ≫ pullback.fst φ (sigmaOpensDesc Y U)) ≫ q' = sV' := by
    rw [Category.assoc]
    exact hSV_4
  have hβ : (r' ≫ pullback.snd φ (sigmaOpensDesc Y U)) ≫ (sigmaOpensDesc Y U ≫ p) = sV' := by
    have h := comp_fst_comp_eq_comp_snd_comp_sigmaOpensDesc Y U W' φ V' r'
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3, hAevalIdentity_17]
    exact hSV_4
  have hu1 := hcover k W' V' q' sV' (r' ≫ pullback.fst φ (sigmaOpensDesc Y U)) hα
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have hu2 := hcover k (sigmaOpensImpl Y U) V' (sigmaOpensDesc Y U ≫ p) sV'
    (r' ≫ pullback.snd φ (sigmaOpensDesc Y U)) hβ
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have hPullbackSigmaOpensDesc : (r' ≫ pullback.fst φ (sigmaOpensDesc Y U)) ≫ φ
      = (r' ≫ pullback.snd φ (sigmaOpensDesc Y U)) ≫ sigmaOpensDesc Y U := by
    simp only [Category.assoc]
    exact comp_fst_comp_eq_comp_snd_comp_sigmaOpensDesc Y U W' φ V' r'
  have hfin : IsStrictPullbackBlowupSeq ((r' ≫ pullback.fst φ (sigmaOpensDesc Y U)) ≫ φ)
      (R k V' sV') B := by
    rw [hPullbackSigmaOpensDesc]
    exact hu2.comp hB
  exact isStrictPullback_of_comp_flat_surjective φ (r' ≫ pullback.fst φ (sigmaOpensDesc Y U))
    (R k W' q') B (R k V' sV') hu1 hfin

end FunctorialResolution

end
