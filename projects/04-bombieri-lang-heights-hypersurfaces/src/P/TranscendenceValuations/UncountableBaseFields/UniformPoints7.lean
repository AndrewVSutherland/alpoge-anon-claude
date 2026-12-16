import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.ValuationIntegrality.TrdegSubmoduleCondition
set_option autoImplicit false

namespace UniformPoints.TowLtSuccSelfTheory.W
open UniformBounds UniformPoints.W Submodule
theorem uniformPoints_35 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (aevalIdentity_6 : UniformBounds.AlgebrCondition) (ptsLeDetIdentity : UniformBounds.SubmoduleTrdegCondition) (uniformBoundsArtinLSeries : UniformBounds.ArtinLSeriesImpl) (ord : UniformBounds.BasisIntermediateFieldCondition) (completionIdentity : UniformBounds.OrderIntermediateFieldCondition) (isAlgebraicIff_2 : UniformBounds.MatrixZModCondition_3) (cn : UniformBounds.MvPowerSeriesOrderCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (elimEqMonomial : UniformBounds.IntermediateFieldInrInlCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition)
    (tow : UniformBounds.BoxConditionLamCondition) : UniformPoints.W.ComputableGeneralTypeCondition := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * EssFiniteTypeIffFgTopIffTheory.isNonarchimedeanFactorial n))) := ⟨_, fun _ => rfl⟩
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), fun n m => ?_, ?_⟩
  · have k : Bd 7 10 (n + m) (n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n) :=
      .mul (.mul (.cardEqAlgebraMap .subInProof_2) (.mul .ackBound (.pow .ackBound .subInProof_2))) (.pow (.succImpl (.mul (.mul .ackBound (.pow .ackBound .subInProof_2)) .ackBound)) .subInProof_2)
    have b : Bd 7 20 (n + m) (a n) := by
      rw [ha, EssFiniteTypeIffFgTopIffTheory.isNonarchimedeanFactorial]
      exact .add .ackBound (.mul .ackBound (.mul (.pow .ackBound .subInProof_2) (.mul (.mul .ackBound .subInProof_2) (.mul .ackBound k.mono))))
    exact Bd.mono (j := 30) (.pow (.add (.succImpl (.mul .ackBound b.mono)) (.add (.succImpl (.mul (.mul (.succImpl (.mul .ackBound b.mono)) .subInProof_2) .subInProof_2)) b.mono)) (.succImpl .subInProof_2))
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ idealSpan_3 g gt cd μ valueNeZero_2 w b b0Impl l r
  obtain ⟨i, i0, ne, -⟩ := (uniformBounds_3 k K fg σ z D f 0).2.2.2.2.2 gt
  exact subringGt_4 sub elimEqMonomial uniformBounds_3 tow (powBoundCastInjective vEqZero aevalIdentity_6 ptsLeDetIdentity uniformBoundsArtinLSeries ord completionIdentity isAlgebraicIff_2 cn n) (ha n) m0 h (n + 1) k k K σ z D idealSpan_3 f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ valueNeZero_2 ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ valueNeZero_2, (elimEqMonomial k k K _ i).1 ne⟩
    ⟨w, b, b0Impl, l, by rwa [finrankLeMinpoly, span_eq]⟩
end UniformPoints.TowLtSuccSelfTheory.W
