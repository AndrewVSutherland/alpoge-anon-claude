import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.ValuationIntegrality.SingleIdentity
import P.TranscendenceValuations.ValuationIntegrality.LLeSubring
set_option autoImplicit false

noncomputable section
namespace UniformPoints.ComputableAdjoinTheory
open IntermediateField GT Set UniformBounds UniformBounds.AdjoinMapTopUniqueTheory
open DynamicalSetting (AlgebraicClosureCarrier)
theorem subringInProof_209 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (totalDegreeIffEval : UniformBounds.SubringContainsSpecialLinear_2) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Algebra AlgebraicClosureCarrier k] {n m : ℕ} (h : UniformPoints.MvPolynomialIsHomogeneousCondition n m)
    (aMemIntermediateField : NumberFieldHeightOneSpectrum k K) (t : Algebra.trdeg k K = n) (gt : GeneralType k K) : subringInProof k K m := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, hCardIdentity_189⟩ := EssFiniteTypeIffFgTopIffTheory.cardIdentity AlgebraicClosureCarrier gt.1 aMemIntermediateField
  have := zeroLocusGt AlgebraicClosureCarrier k₁
  exact UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory.subringInProof_318 vEqZero uniformBounds_7 uniformBounds_3 K₁.val hCardIdentity_189 fr (h k₁ K₁ f₁ hCardIdentity_189 (fr.2.symm.trans t) (totalDegreeIffEval k₁ k K K₁ K₁.val f₂ fr gt))
theorem ratLog (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (totalDegreeIffEval : UniformBounds.SubringContainsSpecialLinear_2) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) : UniformPoints.SubringCondition_7 := by
  rintro ⟨f, cf, hf⟩
  obtain ⟨c, cc, hc⟩ := lLeSubring (H := UniformPoints.MvPolynomialIsHomogeneousCondition) (fun d m j j0Impl h k K _ _ _ _ _ fg aMemIntermediateField t gt => by
    have l := h k K fg aMemIntermediateField t gt
    obtain ⟨σ, _, _, z, D, isHomogeneousIdentity, -⟩ := id l
    exact ((uniformBounds_3 k K isHomogeneousIdentity.fg σ z D isHomogeneousIdentity m).2.2.2.2.1 l).1 j j0Impl) cf hf
  refine ⟨c, cc, fun n => ⟨(hc n).1, fun k K _ _ _ _ aMemIntermediateField le gt => ?_⟩⟩
  obtain ⟨d, z, -, -, -, tb, -⟩ := gt.2
  have t : Algebra.trdeg k K = d := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin d)
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra AlgebraicClosureCarrier F) := by
    have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := zeroLocusGt k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := evalEqSum.2 k K gt.1 F
  exact UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory.subringInProof_203 vEqZero uniformBounds_7 uniformBounds_3 j gt.1 aMemIntermediateField fr (subringInProof_209 vEqZero totalDegreeIffEval uniformBounds_7 uniformBounds_3 ((hc n).2 d (Nat.cast_le.1 (t.ge.trans le))) (evalEqSum.1 k F L K j gt.1 aMemIntermediateField fr).1 (fr.2.trans t)
    (sub k F L K j gt (InjectiveOfLinearIndependentIsTheory.intermediateFieldInProof_20 j fr.1 gt.1) (InjectiveOfLinearIndependentIsTheory.isAlgebraicAdjoin_5 _ fr.1)))
end UniformPoints.ComputableAdjoinTheory
