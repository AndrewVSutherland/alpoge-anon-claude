module
public import P.SmallPlaneModels.ReducedLatticeBases.ArithmeticCondition

public section

namespace Arithmetic.CurveReduction.MatrixPosDefCondition_2

open NumberField Module

namespace NumberFieldToFunInfinitePlaceData

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private lemma toFunEqZero_2 (N : NumberFieldToFunInfinitePlaceData K E) (w : InfinitePlace K) : N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private lemma toFunIdentity_3 (N : NumberFieldToFunInfinitePlaceData K E) (w : InfinitePlace K) (s : E) :
    N.toFun w (-s) = N.toFun w s := by
  rw [← neg_one_smul K s, N.smul, InfinitePlace.coe_apply, AbsoluteValue.map_neg,
    AbsoluteValue.map_one, one_mul]

private lemma toFunNonneg (N : NumberFieldToFunInfinitePlaceData K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, toFunEqZero_2, toFunIdentity_3] at h
  linarith

private lemma toFunBound_3 (N : NumberFieldToFunInfinitePlaceData K E) (w : InfinitePlace K) {α : Type*}
    (t : Finset α) (f : α → E) : N.toFun w (∑ i ∈ t, f i) ≤ ∑ i ∈ t, N.toFun w (f i) :=
  Finset.le_sum_of_subadditive (N.toFun w) (N.toFunEqZero_2 w).le (N.add_le w) t f

end NumberFieldToFunInfinitePlaceData

theorem lamC : NumberFieldBasisCondition_12 := by
  intro K _ _ E _ _ N ι _ b N' b' mvPolynomialInProof_1020 lam δ C' C'' hN' hb' expInProof_154 hlam hC' hC'' hSpanGtWithLp hδ hsize
    w s
  have hq : (Submodule.span K {b none}).mkQ s = ∑ a, b.repr s (some a) • b' a := by
    conv_lhs => rw [← b.sum_repr s]
    rw [map_sum, Fintype.sum_option, map_smul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _), smul_zero,
      zero_add]
    simp only [map_smul, hb']
  have hcoord : ∀ a, w (b.repr s (some a)) ≤ C' * N.toFun w s / mvPolynomialInProof_1020 a := by
    intro a
    have h := b'.repr_sum_self (fun a => b.repr s (some a))
    rw [← hq] at h
    rw [← congrFun h a]
    exact (hSpanGtWithLp a w _).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hN' w s) hC') (expInProof_154 a).le)
  refine ⟨?_, hcoord⟩
  have hc : b.repr s none • b none = s - ∑ a, b.repr s (some a) • b (some a) := by
    rw [eq_sub_iff_add_eq, ← Fintype.sum_option (fun o => b.repr s o • b o), b.sum_repr]
  have htermImpl : ∀ a, N.toFun w (b.repr s (some a) • b (some a)) ≤ C' * C'' * N.toFun w s := by
    intro a
    rw [N.smul]
    calc w (b.repr s (some a)) * N.toFun w (b (some a))
        ≤ C' * N.toFun w s / mvPolynomialInProof_1020 a * (C'' * mvPolynomialInProof_1020 a) :=
          mul_le_mul (hcoord a) (hsize a w) (N.toFunNonneg w _)
            (div_nonneg (mul_nonneg hC' (N.toFunNonneg w s)) (expInProof_154 a).le)
      _ = C' * C'' * N.toFun w s := by field_simp [(expInProof_154 a).ne']
  have hkeyImpl : w (b.repr s none) * N.toFun w (b none) ≤
      (1 + Fintype.card ι * C' * C'') * N.toFun w s := by
    rw [← N.smul, hc, sub_eq_add_neg]
    calc N.toFun w (s + -∑ a, b.repr s (some a) • b (some a))
        ≤ N.toFun w s + ∑ a, N.toFun w (b.repr s (some a) • b (some a)) := by
          refine (N.add_le w _ _).trans ?_
          gcongr
          rw [N.toFunIdentity_3]
          exact N.toFunBound_3 w _ _
      _ ≤ N.toFun w s + ∑ _a : ι, C' * C'' * N.toFun w s := by
          gcongr with a
          exact htermImpl a
      _ = (1 + Fintype.card ι * C' * C'') * N.toFun w s := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hb0Impl := N.toFunNonneg w (b none)
  have hValuationEqZeroLtIff : 0 < δ := by
    by_contra h
    have : δ * N.toFun w (b none) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hb0Impl
    linarith [hδ w]
  rw [le_div_iff₀ hlam]
  calc w (b.repr s none) * lam ≤ w (b.repr s none) * (δ * N.toFun w (b none)) :=
        mul_le_mul_of_nonneg_left (hδ w) (by positivity)
    _ = δ * (w (b.repr s none) * N.toFun w (b none)) := by ring
    _ ≤ δ * ((1 + Fintype.card ι * C' * C'') * N.toFun w s) :=
        mul_le_mul_of_nonneg_left hkeyImpl hValuationEqZeroLtIff.le
    _ = δ * (1 + Fintype.card ι * C' * C'') * N.toFun w s := by ring

end Arithmetic.CurveReduction.MatrixPosDefCondition_2
