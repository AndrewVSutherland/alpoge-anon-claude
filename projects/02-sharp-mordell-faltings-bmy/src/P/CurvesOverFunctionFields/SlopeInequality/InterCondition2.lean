import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem interCondition : InterCondition_3 := by
  intro cl k F _ _ _ _ X
  have hM := cl.unfoldVAdd
  have hA := cl.addValuationWithTop
  have hloc : ∀ (P : PlaceImpl k F) n f, f ∈ detLog P n ↔ P.oneLeFinrank n f := by
    intro P n f
    refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
    induction hf using Submodule.span_induction with
    | mem f hf => exact hf
    | zero => exact P.inlInProof_5 n
    | add f g _ _ hf hg => exact hA k F P n f g hf hg
    | smul c f _ hf =>
      rw [Algebra.smul_def]
      simpa using P.algebraMapInProof_3 hM (P.algebraMapInProof_4 cl.ratFunc c) hf
  refine ⟨hloc, fun E => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext f
    rw [cl.placeCondition, Submodule.mem_iInf]
    exact forall_congr' fun P => (hloc P _ f).symm
  · intro E' f hf f' hf'
    rw [cl.placeCondition] at hf hf' ⊢
    intro P
    rw [Finsupp.add_apply, neg_add]
    exact P.algebraMapInProof_3 hM (hf P) (hf' P)
  · intro f
    by_cases hf : f = 0
    · simp [hf, PlaceImpl.oneLeFinrank]
    · refine ((cl.ratFunc_4 k F f hf).union E.support.finite_toSet).subset ?_
      intro P hP
      simp only [Set.mem_setOf_eq] at hP
      by_contra hNeInProof
      simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
        not_not] at hNeInProof
      obtain ⟨h1, h2⟩ := hNeInProof
      exact hP (Or.inr (by omega))
  · intro hg
    have rr := cl.saturationInProof k F X E
    have hpos : 0 < finrank k (pImpl k E) := by omega
    have hNeInProof : pImpl k E ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨f, hf, rEqZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
    exact ⟨f, hf, rEqZero⟩
  · intro hg P
    have nb := cl.ratFunc_14 k F E P hg
    have : FiniteDimensional k (pImpl k (E - Finsupp.single P 1)) := cl.ratFunc_5 k F _
    have hnot : ¬ pImpl k E ≤ pImpl k (E - Finsupp.single P 1) := fun hle => by
      have := Submodule.finrank_mono hle
      omega
    obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 hnot
    have rEqZero : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
    refine ⟨f, hf, rEqZero, ?_⟩
    rw [cl.placeCondition] at hf hf'
    obtain ⟨Q, hQ⟩ := not_forall.1 hf'
    have hQP : Q = P := by
      by_contra hNeInProof
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm hNeInProof] using hf Q
    subst hQP
    have h1 := (Q.valuationIdentityIff rEqZero).1 (hf Q)
    have h2 : ¬ (-((E - Finsupp.single Q 1 : EqnLocallyOpensToBaseData k F) Q) ≤ Q.valuationIdentity f) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  · intro f hf rEqZero T
    have hdivImpl := cl.arithmeticCondition_2 k F f rEqZero
    rw [cl.placeCondition] at hf
    have hnn : ∀ P, 0 ≤ (evalLePow k f + E) P := fun P => by
      rw [Finsupp.add_apply, valuationIdentityIdentity_4 cl.ratFunc_4 rEqZero]
      have := (P.valuationIdentityIff rEqZero).1 (hf P)
      omega
    have hsum : ∑ P ∈ T, (P.valuationIdentity f + E P) = ∑ P ∈ T, (evalLePow k f + E) P := Finset.sum_congr rfl fun P _ => by
      rw [Finsupp.add_apply, valuationIdentityIdentity_4 cl.ratFunc_4 rEqZero]
    have hdegImpl : E.asIdealEqP = (evalLePow k f + E).asIdealEqP := by rw [mLeAdd, hdivImpl, zero_add]
    rw [hsum, hdegImpl]
    calc ∑ P ∈ T, (evalLePow k f + E) P = ∑ P ∈ T.filter (· ∈ (evalLePow k f + E).support), (evalLePow k f + E) P := by
          rw [Finset.sum_filter_of_ne]
          intro P _ h
          exact Finsupp.mem_support_iff.2 h
      _ ≤ ∑ P ∈ (evalLePow k f + E).support, (evalLePow k f + E) P :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => (Finset.mem_filter.1 hP).2) (fun P _ _ => hnn P)
      _ = (evalLePow k f + E).asIdealEqP := rfl
  · intro hg P h
    have hb : X.R 1 (-E) = ⊥ := cl.arithmeticCondition_5 k F (1 • X.K + -E) (by
      rw [mLeAdd, mulIdentity_59, one_mul, mapNegEq, cl.ratFunc_7 k F X]
      omega)
    have hSpanGtWithLp := (cl.dualInProof_7 k F X E {P} fun _ => h).2 (by
      intro q hq
      rw [hb, Submodule.mem_bot] at hq
      subst hq
      simp [Frame.finrankBound, PlaceImpl.aevalEqZero_4, PlaceImpl.valuationEqWithZero])
    obtain ⟨f, h1, h2⟩ := hSpanGtWithLp
    exact ⟨f, h1 P (Finset.mem_singleton_self P), fun P' hP' => h2 P' (by simpa using hP')⟩

end Arithmetic.FunctionFieldCurves.SlopeInequality
