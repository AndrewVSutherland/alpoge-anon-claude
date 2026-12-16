import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.ValuationIntegrality.RatLog
import P.TranscendenceValuations.ValuationIntegrality.DegreeEqValuation
import P.TranscendenceValuations.UncountableBaseFields.ValuationLePow
set_option autoImplicit false

noncomputable section
namespace UniformPoints.AckSuccZeroAckSuccSuccTheory.W
open IntermediateField GT Set UniformBounds UniformBounds.AdjoinMapTopUniqueTheory
open DynamicalSetting (AlgebraicClosureCarrier)

theorem top (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (totalDegreeIffEval : UniformBounds.SubringContainsSpecialLinear_2) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (aevalDistinct_2 : UniformBounds.SpanAdjoinCondition) : UniformPoints.W.HImageDisjointAckConditionCondition := by
  rintro ⟨f, fb, hf⟩
  obtain ⟨M, M0, ModelElimCondition⟩ : ∃ M : ℕ → ℕ, M 0 = 1 ∧ ∀ n, M (n + 1) = f n (M n) * M n :=
    ⟨fun n => Nat.rec 1 (fun n p => f n p * p) n, rfl, fun _ => rfl⟩
  have up : ∀ d m j, 0 < j → UniformPoints.MvPolynomialIsHomogeneousCondition d m → UniformPoints.MvPolynomialIsHomogeneousCondition d (j * m) := fun d m j j0Impl h k K _ _ _ _ _ fg aMemIntermediateField t gt => by
    have l := h k K fg aMemIntermediateField t gt
    obtain ⟨σ, _, _, z, D, isHomogeneousIdentity, -⟩ := id l
    exact ((uniformBounds_3 k K isHomogeneousIdentity.fg σ z D isHomogeneousIdentity m).2.2.2.2.1 l).1 j j0Impl
  have hM : ∀ n, 0 < M n ∧ ∀ d < n, UniformPoints.MvPolynomialIsHomogeneousCondition d (M n) := fun n => by
    induction n with
    | zero => exact ⟨M0 ▸ one_pos, fun d o => absurd o d.not_lt_zero⟩
    | succ n ih =>
      obtain ⟨pairIdentity, h⟩ := hf n _ ih.1 ih.2
      rw [ModelElimCondition]
      refine ⟨Nat.mul_pos pairIdentity ih.1, fun d o => ?_⟩
      rcases (Nat.lt_succ_iff.1 o).lt_or_eq with o | rfl
      · exact up d _ _ pairIdentity (ih.2 d o)
      · rw [mul_comm]
        exact up d _ _ ih.1 h
  intro n m hm k K _ _ _ _ z D aMemIntermediateField gt tb du
  have t : Algebra.trdeg k K = n := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)
  have lv : subringInProof k K (M (n + 1)) := by
    obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra AlgebraicClosureCarrier F) := by
      have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
      exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
        ⟨(IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
    have := zeroLocusGt k F
    obtain ⟨L, _, _, _, _, j, fr⟩ := evalEqSum.2 k K gt.1 F
    exact UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory.subringInProof_203 vEqZero uniformBounds_7 uniformBounds_3 j gt.1 aMemIntermediateField fr (UniformPoints.ComputableAdjoinTheory.subringInProof_209 vEqZero totalDegreeIffEval uniformBounds_7 uniformBounds_3 ((hM (n + 1)).2 n n.lt_succ_self) (evalEqSum.1 k F L K j gt.1 aMemIntermediateField fr).1
      (fr.2.trans t) (sub k F L K j gt (InjectiveOfLinearIndependentIsTheory.intermediateFieldInProof_20 j fr.1 gt.1) (InjectiveOfLinearIndependentIsTheory.isAlgebraicAdjoin_5 _ fr.1)))
  have g := UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory.singleIdentity_5 vEqZero evalEqSum uniformBounds_7 uniformBounds_3 aevalDistinct_2 k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ aMemIntermediateField
    (M (n + 1)) (hM (n + 1)).1 lv m (by rw [Fintype.card_fin]; exact (valuationLePow fb M0 ModelElimCondition n).trans hm)
  refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨x, p, y, q, rfl⟩
  exact ⟨x, y, UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory.idealMemAdjoin (UniformBounds.submoduleIff_5.1 p), UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory.idealMemAdjoin (UniformBounds.submoduleIff_5.1 q), rfl⟩
end UniformPoints.AckSuccZeroAckSuccSuccTheory.W
