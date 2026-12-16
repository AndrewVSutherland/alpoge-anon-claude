import P.TranscendenceValuations.TranscendenceBasisExistence.ValuationIffUniformBoundsCondition
import P.TranscendenceValuations.TaylorEmbeddings.FgTopIffAlgebraicClosure
import P.TranscendenceValuations.CurvePlaces.WEqAdjoin

set_option autoImplicit false
namespace UniformBounds.CertFiniteEmptyTheory
open IntermediateField GT Set EssFiniteTypeIffFgTopIffTheory
open DynamicalSetting (AlgebraicClosureCarrier)

theorem uniformBounds_66 : UniformBounds.IsAlgClosedSubmoduleCondition_3 := by
  intro _ down r k F L _ _ _ _ _ _ _ _ K _ _ j _ f fr W gt
  let _ : Algebra AlgebraicClosureCarrier k := (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosureCarrier) (M := k)).toRingHom.toAlgebra
  obtain ⟨s, G, fs, subgroupInProof_16, -, analyticAtId, instLogDetMax⟩ := algebraMapInProof_160.algebraMapIdentity_4 f finite_empty
  obtain ⟨s', g, analyticAtNeSum, fg, -, tg, dg⟩ := algebraMapInProof_160.algebraMapIdentity_4 gt.1 finite_empty
  have hEvalEqBy : adjoin F (j '' G) = ⊤ := by rw [← adjoinIdentity_7, analyticAtId, coe_top, image_univ, fr.1]
  choose t finiteTypeEqSpec ht using fun w : W => aMemE (hEvalEqBy.ge (mem_top (x := w.1)))
  obtain ⟨S, dualInProof_2, a, b⟩ : ∃ S : Set F, S.Finite ∧ s' ⊆ S ∧ ∀ w ∈ g, t w ⊆ S :=
    ⟨s' ∪ ⋃ w ∈ g, t w, analyticAtNeSum.union (fg.biUnion fun w _ => finiteTypeEqSpec w), subset_union_left, fun w m => (subset_biUnion_of_mem (u := t) m).trans subset_union_right⟩
  obtain ⟨M, k₀, hM, f₀, h₀⟩ := algebraMapIff_10 (k := k) AlgebraicClosureCarrier (((fs.image (algebraMap k L)).union (dualInProof_2.image (algebraMap F L))).union (subgroupInProof_16.image j))
  have := zeroLocusGt AlgebraicClosureCarrier k₀
  obtain ⟨j', hj⟩ : ∃ j' : adjoin k₀ G →ₐ[k₀] L, ∀ a, j' a = j a := ⟨(j.restrictScalars k₀).comp (adjoin k₀ G).val, fun _ => rfl⟩
  have monoMvPolynomial : j '' G ⊆ range j' := by
    rintro _ ⟨x, m, rfl⟩
    exact ⟨⟨x, subset_adjoin _ _ m⟩, hj _⟩
  have fr' : LeadInlCarrier F j' := ⟨top_unique (hEvalEqBy.ge.trans (adjoin.mono _ _ _ monoMvPolynomial)), fr.2.trans (instLogDetMax k₀ fun x m => ⟨⟨x, (h₀ x).2 (hM (.inl (.inl ⟨x, m, rfl⟩)))⟩, rfl⟩)⟩
  have equivFinInProof : NumberFieldHeightOneSpectrum k₀ (adjoin k₀ S) := adjoinInProof_6 (IsScalarTower.toAlgHom k F L) h₀ fun x m => hM (.inl (.inr ⟨x, m, rfl⟩))
  have dotProductInProof : NumberFieldHeightOneSpectrum k₀ (adjoin k₀ G) := adjoinInProof_6 j h₀ fun x m => hM (.inr ⟨x, m, rfl⟩)
  obtain ⟨C, hC⟩ := wEqAdjoin down j' (algebraMapInProof_160.intermediateFieldAdjoin_8 subgroupInProof_16) fr' (adjoin k₀ S) W gt fg tg (dg _ fun x m => ⟨⟨x, subset_adjoin _ _ (a m)⟩, rfl⟩)
    (fun w m => ht w (adjoin (adjoin k₀ S) (range j')).toSubfield
      (fun c n => IntermediateField.algebraMap_mem (adjoin (adjoin k₀ S) (range j')) (⟨c, subset_adjoin _ _ (b w m n)⟩ : adjoin k₀ S)) (monoMvPolynomial.trans (subset_adjoin _ _)))
    fun L₀ j₀ h => r k₀ (adjoin k₀ S) L₀ (adjoin k₀ G) j₀ f₀ (algebraMapInProof_160.intermediateFieldAdjoin_8 dualInProof_2) equivFinInProof (algebraMapInProof_160.intermediateFieldAdjoin_8 subgroupInProof_16) dotProductInProof h
  refine ⟨adjoin k (Subtype.val '' (C : Set (adjoin k₀ G))), ?_⟩
  rw [adjoinIdentity_7, image_image, hC]
  exact congrArg _ (image_congr fun x _ => hj x)
end UniformBounds.CertFiniteEmptyTheory
