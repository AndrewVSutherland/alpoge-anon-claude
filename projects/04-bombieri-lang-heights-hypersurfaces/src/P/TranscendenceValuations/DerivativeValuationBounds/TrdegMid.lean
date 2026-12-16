import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
import P.TranscendenceValuations.DerivativeValuationBounds.FactorialBound
import P.TranscendenceValuations.DerivativeValuationBounds.EraseInductionSumDisjSum
import P.TranscendenceValuations.DerivativeValuationBounds.CmpDown
import P.TranscendenceValuations.TrdegIntermediateFields.TransitionMap

set_option autoImplicit false
noncomputable section
namespace UniformBounds.AdjoinMapTopUniqueTheory
open IntermediateField GT Set
open DynamicalSetting (AlgebraicClosureCarrier)
variable {k F K L σ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [Fintype σ] [DecidableEq σ]

variable (k K) in
def subgroupInProof_3 (w : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), subringInProof_4 (k := k) z D ∧ AdjoinDerivationCondition k (ratFuncSubmodule D w : Set K)

theorem matrixInProof_6 {D : σ → Derivation k K K} {m : ℕ} {g : K} : g ∈ ratFuncSubmodule D m ↔ TwoFamGenSymData D m (fun _ => 1) g := by simp only [ratFuncSubmodule, submoduleIff_5]

variable [CharZero k]

theorem powNeZero (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) {w : ℕ} (h : subgroupInProof_3 k K w) {z : σ → K} {D : σ → Derivation k K K} (isHomogeneousIdentity : subringInProof_4 z D) : AdjoinDerivationCondition k (ratFuncSubmodule D w : Set K) := by
  obtain ⟨σ', _, _, z', D', hUniformBoundsEqBy, a⟩ := h
  obtain ⟨c, c0, hc⟩ := (uniformBounds_3 k K isHomogeneousIdentity.fg σ' z' D' hUniformBoundsEqBy w).2.2.1 σ z D isHomogeneousIdentity
  exact submoduleMemSubring (pow_ne_zero w c0) (fun g p => (hc w g).1 p) a

theorem algebraMapIdentity (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (aevalDistinct_2 : UniformBounds.SpanAdjoinCondition) [Algebra AlgebraicClosureCarrier k] (f : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k) {n m w : ℕ} (m0 : 0 < m) (t : Algebra.trdeg k K = n)
    (h : subringInProof k K m) (hw : (n + 1) * m + 1 + m + m * ((n + 1) * m + 1) ≤ w) : subgroupInProof_3 k K w := by
  obtain ⟨σ, _, _, z, D, isHomogeneousIdentity, g, g0Impl, hg⟩ := h
  have c : Fintype.card σ = n := by
    have e := isHomogeneousIdentity.tb.cardinalMk_eq_trdeg.trans t
    rw [Cardinal.mk_fintype] at e
    exact_mod_cast e
  have sp := aevalDistinct_2 k K isHomogeneousIdentity.fg σ z D isHomogeneousIdentity f m g g0Impl hg
  rw [c] at sp
  exact ⟨σ, _, _, z, D, isHomogeneousIdentity, largeImpl (ratFuncSubmodule D) (matrixInProof_6.2 fun O _ => mvPolynomialEqZero_2.2 (map_one _).le)
    (fun a => (uniformBounds_3 k K isHomogeneousIdentity.fg σ z D isHomogeneousIdentity a).2.1) z m0 g0Impl
    (matrixInProof_6.2 fun O o => (hg O o).mono ((inv_le_one₀ (valuePos_14 z O)).2 (oneBound_2 z O)))
    (fun i => matrixInProof_6.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (valuePos_14 z O)).2 ((heightBound z O i).trans_eq (one_mul _).symm))) sp hw⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem algebraicIndependentEqZero (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (j : K →ₐ[k] L) (f : IntermediateFieldCharZeroCondition k K) (aMemIntermediateField : NumberFieldHeightOneSpectrum k K)
    (fr : LeadInlCarrier F j) (w : ℕ) : subgroupInProof_3 k K w ↔ subgroupInProof_3 F L w := by
  classical
  have := zeroLocusGt k F
  obtain ⟨σ, _, z, tb⟩ := StopLinTheory.existsIsTranscendenceBasis f
  have := Fintype.ofFinite σ
  have isTranscendenceBasisInProof_33 : IsTranscendenceBasis F (j ∘ z) :=
    (StopLinTheory.evalBoundInProof_3 j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (StopLinTheory.vanishingIdealIff j tb fr.1)
  obtain ⟨D, isHomogeneousIdentity, -⟩ := (vEqZero k K f σ z tb).1
  obtain ⟨D', hUniformBoundsEqBy, -⟩ := (vEqZero F L (InjectiveOfLinearIndependentIsTheory.intermediateFieldInProof_20 j fr.1 f) σ _ isTranscendenceBasisInProof_33).1
  have e := uniformBounds_7 k F L K j aMemIntermediateField fr σ z D D' w isHomogeneousIdentity hUniformBoundsEqBy
  refine ⟨fun h => ⟨σ, inferInstance, inferInstance, _, D', hUniformBoundsEqBy, ?_⟩,
    fun h => ⟨σ, inferInstance, inferInstance, z, D, isHomogeneousIdentity, transitionMapImpl j (evalEqSum.1 k F L K j f aMemIntermediateField fr).2.1 ?_⟩⟩
  · rw [e]
    exact up j fr.1 (powNeZero uniformBounds_3 h isHomogeneousIdentity)
  · rw [← e]
    exact powNeZero uniformBounds_3 h hUniformBoundsEqBy

theorem mid (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (totalDegreeIffEval : UniformBounds.SubringContainsSpecialLinear_2) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) [Algebra AlgebraicClosureCarrier k] {n w : ℕ}
    (h : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Algebra AlgebraicClosureCarrier k], IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → NumberFieldHeightOneSpectrum k K →
      Algebra.trdeg k K = n → GeneralType k K → subgroupInProof_3 k K w) (aMemIntermediateField : NumberFieldHeightOneSpectrum k K) (t : Algebra.trdeg k K = n)
    (gt : GeneralType k K) : subgroupInProof_3 k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, hCardIdentity_189⟩ := EssFiniteTypeIffFgTopIffTheory.cardIdentity AlgebraicClosureCarrier gt.1 aMemIntermediateField
  have := zeroLocusGt AlgebraicClosureCarrier k₁
  exact (algebraicIndependentEqZero vEqZero evalEqSum uniformBounds_7 uniformBounds_3 K₁.val f₂ hCardIdentity_189 fr w).1 (h k₁ K₁ f₁ hCardIdentity_189 (fr.2.symm.trans t) (totalDegreeIffEval k₁ k K K₁ K₁.val f₂ fr gt))

theorem hmkImpl : UniformBounds.GeneralPositionBoundedDegree_3 := by
  intro vEqZero sub totalDegreeIffEval evalEqSum _ uniformBounds_7 uniformBounds_3 _ aevalDistinct_2 hm0 n
  obtain ⟨m, m0, hm⟩ := hm0 n
  refine ⟨(n + 1) * m + 1 + m + m * ((n + 1) * m + 1), fun w hw k K _ _ _ _ z D aMemIntermediateField gt tb du => ?_⟩
  have isHomogeneousIdentity : subringInProof_4 z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra AlgebraicClosureCarrier F) := by
    have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := zeroLocusGt k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := evalEqSum.2 k K gt.1 F
  have g := powNeZero uniformBounds_3 ((algebraicIndependentEqZero vEqZero evalEqSum uniformBounds_7 uniformBounds_3 j gt.1 aMemIntermediateField fr w).2 (mid vEqZero totalDegreeIffEval evalEqSum uniformBounds_7 uniformBounds_3 (n := n)
    (fun k K _ _ _ _ _ f aMemIntermediateField t gt => algebraMapIdentity uniformBounds_3 aevalDistinct_2 f m0 t (hm k K f aMemIntermediateField t gt) hw) (evalEqSum.1 k F L K j gt.1 aMemIntermediateField fr).1
    (fr.2.trans (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)))
    (sub k F L K j gt (InjectiveOfLinearIndependentIsTheory.intermediateFieldInProof_20 j fr.1 gt.1) (InjectiveOfLinearIndependentIsTheory.isAlgebraicAdjoin_5 _ fr.1)))) isHomogeneousIdentity
  have rr : ∀ g, g ∈ ratFuncSubmodule D w → Regular D w g := fun g h => (InjectiveOfLinearIndependentIsTheory.injectiveIff D w g).2 fun O o =>
    (matrixInProof_6.1 h O o).imp fun _ hu => ⟨hu.1, hu.2.trans_eq (one_mul _)⟩
  refine top_unique (g.ge.trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨a, p, b, q, rfl⟩
  exact ⟨a, b, rr a p, rr b q, rfl⟩

end UniformBounds.AdjoinMapTopUniqueTheory
