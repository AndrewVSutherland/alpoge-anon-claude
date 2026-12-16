import P.TranscendenceValuations.EffectiveIdealMembership.UniformCmpCondition
import P.TranscendenceValuations.DerivativeValuationBounds.TrdegMid
import P.TranscendenceValuations.ValuationIntegrality.IsAlgebraic
set_option autoImplicit false

noncomputable section
namespace UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory
open IntermediateField GT Set UniformBounds UniformBounds.AdjoinMapTopUniqueTheory
open DynamicalSetting (AlgebraicClosureCarrier)
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [CharZero k]
section
variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] {m : ℕ}

theorem subringInProof_318 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (j : K →ₐ[k] L) (aMemIntermediateField : NumberFieldHeightOneSpectrum k K) (fr : UniformBounds.LeadInlCarrier F j) (h : subringInProof k K m) : subringInProof F L m := by
  have := zeroLocusGt k F
  obtain ⟨σ, _, _, z, D, isHomogeneousIdentity, g, g0Impl, hg⟩ := h
  have isTranscendenceBasisInProof_33 : IsTranscendenceBasis F (j ∘ z) :=
    (StopLinTheory.evalBoundInProof_3 j isHomogeneousIdentity.tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (StopLinTheory.vanishingIdealIff j isHomogeneousIdentity.tb fr.1)
  obtain ⟨D', hUniformBoundsEqBy, -⟩ := (vEqZero F L (InjectiveOfLinearIndependentIsTheory.intermediateFieldInProof_20 j fr.1 isHomogeneousIdentity.fg) σ _ isTranscendenceBasisInProof_33).1
  have r : ∀ a ∈ ratFuncSubmodule D m, j a ∈ ratFuncSubmodule D' m := fun a ha => (uniformBounds_7 k F L K j aMemIntermediateField fr σ z D D' m isHomogeneousIdentity hUniformBoundsEqBy).ge (Submodule.subset_span ⟨a, ha, rfl⟩)
  have a1 := r g (matrixInProof_6.2 fun O o => (hg O o).mono ((inv_le_one₀ (valuePos_14 z O)).2 (oneBound_2 z O)))
  have a2 := fun i => r (z i * g) (matrixInProof_6.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (valuePos_14 z O)).2 ((heightBound z O i).trans_eq (one_mul _).symm)))
  have j0Impl : j g ≠ 0 := (map_ne_zero j).2 g0Impl
  refine (uniformBounds_3 F L hUniformBoundsEqBy.fg σ _ D' hUniformBoundsEqBy m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, a1, j0Impl⟩,
    isAlgebraicAdjoin_8 (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, a2 i, _, a1, ?_⟩)) isTranscendenceBasisInProof_33.isAlgebraic_field⟩
  rw [map_mul, mul_div_cancel_right₀ _ j0Impl]
  rfl

theorem subringInProof_203 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (j : K →ₐ[k] L) (f : IntermediateFieldCharZeroCondition k K) (aMemIntermediateField : NumberFieldHeightOneSpectrum k K) (fr : UniformBounds.LeadInlCarrier F j) (h : subringInProof F L m) : subringInProof k K m := by
  classical
  have := zeroLocusGt k F
  obtain ⟨σ, _, z, tb⟩ := StopLinTheory.existsIsTranscendenceBasis f
  have := Fintype.ofFinite σ
  have isTranscendenceBasisInProof_33 : IsTranscendenceBasis F (j ∘ z) :=
    (StopLinTheory.evalBoundInProof_3 j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (StopLinTheory.vanishingIdealIff j tb fr.1)
  obtain ⟨D, isHomogeneousIdentity, -⟩ := (vEqZero k K f σ z tb).1
  obtain ⟨D', hUniformBoundsEqBy, -⟩ := (vEqZero F L (InjectiveOfLinearIndependentIsTheory.intermediateFieldInProof_20 j fr.1 f) σ _ isTranscendenceBasisInProof_33).1
  have e := uniformBounds_7 k F L K j aMemIntermediateField fr σ z D D' m isHomogeneousIdentity hUniformBoundsEqBy
  obtain ⟨n0, al⟩ := (uniformBounds_3 F L hUniformBoundsEqBy.fg σ _ D' hUniformBoundsEqBy m).2.2.2.1.1 h
  have n1 : ratFuncSubmodule D m ≠ ⊥ := fun b => n0 (by rw [e, b]; simp)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 n1
  refine (uniformBounds_3 k K f σ z D isHomogeneousIdentity m).2.2.2.1.2 ⟨n1, isAlgebraicInProof_9 (F := F) j _ (isAlgebraicAdjoin_8 (adjoin_le_iff.2 ?_) al)
    (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ)) fr.2⟩
  have q : ∀ y ∈ ratFuncSubmodule D' m, y / j u ∈ adjoin F (range (j.comp (adjoin k {a | ∃ g ∈ ratFuncSubmodule D m, ∃ g' ∈ ratFuncSubmodule D m, a = g / g'}).val)) := fun y hy =>
    isHomogeneousEqEval _ (fun c => IntermediateField.algebraMap_mem _ c) (by
      rintro _ ⟨a, ha, rfl⟩
      exact subset_adjoin _ _ (mem_range.2 ⟨⟨a / u, subset_adjoin _ _ (mem_setOf.2 ⟨a, ha, u, hu, rfl⟩)⟩, map_div₀ j a u⟩)) (e.le hy)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [← div_div_div_cancel_right₀ ((map_ne_zero j).2 u0) a b]
  exact div_mem (q a ha) (q b hb)
end

theorem subgroupInProof_61 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (aevalDistinct_2 : UniformBounds.SpanAdjoinCondition) [Algebra AlgebraicClosureCarrier k] {n m w : ℕ} (f : IntermediateFieldCharZeroCondition k K) (aMemIntermediateField : NumberFieldHeightOneSpectrum k K)
    (t : Algebra.trdeg k K = n) (m0 : 0 < m) (h : subringInProof k K m) (hw : (n + 2) * (m + 1) ^ 2 ≤ w) : subgroupInProof_3 k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, hCardIdentity_189⟩ := EssFiniteTypeIffFgTopIffTheory.cardIdentity AlgebraicClosureCarrier f aMemIntermediateField
  have := zeroLocusGt AlgebraicClosureCarrier k₁
  exact (algebraicIndependentEqZero vEqZero evalEqSum uniformBounds_7 uniformBounds_3 K₁.val f₂ hCardIdentity_189 fr w).1 (algebraMapIdentity uniformBounds_3 aevalDistinct_2 f₁ m0 (fr.2.symm.trans t) (subringInProof_203 vEqZero uniformBounds_7 uniformBounds_3 K₁.val f₂ hCardIdentity_189 fr h)
    ((Nat.le.intro (k := m * m + n * m + n + m + 1) (by ring)).trans hw))

theorem singleIdentity_5 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (aevalDistinct_2 : UniformBounds.SpanAdjoinCondition) : UniformPoints.UniformBoundsSubringCondition := by
  intro k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity aMemIntermediateField m m0 lv w hw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra AlgebraicClosureCarrier F) := by
    have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := zeroLocusGt k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := evalEqSum.2 k K fg F
  exact powNeZero uniformBounds_3 ((algebraicIndependentEqZero vEqZero evalEqSum uniformBounds_7 uniformBounds_3 j fg aMemIntermediateField fr w).2 (subgroupInProof_61 vEqZero evalEqSum uniformBounds_7 uniformBounds_3 aevalDistinct_2 (InjectiveOfLinearIndependentIsTheory.intermediateFieldInProof_20 j fr.1 fg) (evalEqSum.1 k F L K j fg aMemIntermediateField fr).1
    (fr.2.trans (isHomogeneousIdentity.tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ))) m0 (subringInProof_318 vEqZero uniformBounds_7 uniformBounds_3 j aMemIntermediateField fr lv) hw)) isHomogeneousIdentity
end UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory
