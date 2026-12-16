import P.EffectiveVojtaInequality.HeightBounds.ArithmeticCondition

noncomputable section
namespace Arithmetic.TangentFormHeights.ValuationConditionCondition
open Finset V V.valuationInProof

namespace SystemOrderReductionHypotheses_2

theorem mulEqInl_3 (S : System) {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.OrderReductionHypotheses x v) (I : S.σ → S.σ ⊕ S.ν) (s : S.σ) {b : S.σ ⊕ S.ν} (hb : S.β b = S.β (.inl s)) :
    SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v I * x b = ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v (Function.update I t b) := by
  classical
  set A : Matrix S.σ S.σ F := Matrix.of fun r t => v r (I t) with hA
  have hc : ∀ t, Matrix.cramer A (fun r => v r b) t = SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v (Function.update I t b) := by
    intro t
    rw [Matrix.cramer_apply, SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm]
    congr 1
    ext r t'
    by_cases ht : t' = t
    · subst ht
      simp
    · simp [hA, ht]
  have e := congrArg (fun y : S.σ → F =>
    ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * y r)
    (Matrix.mulVec_cramer A (fun r => v r b))
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hc] at e
  have lhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)),
      x (.inl r) * ∑ t, A r t * SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v (Function.update I t b) =
      ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
        SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v (Function.update I t b) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, ← SumWeightXMulPderivDetPermuteTheory.univIdentity_24 S h]
    rfl
  have rhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * (A.det * v r b) =
      SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v I * x b := by
    simp only [mul_left_comm _ A.det, ← Finset.mul_sum, SumWeightXMulPderivDetPermuteTheory.univIdentity_24 S h, hb, ite_true]
    rfl
  rw [← lhs, ← rhs]
  exact e.symm

end SystemOrderReductionHypotheses_2

theorem abvHmaxt : SystemOrderReductionHypotheses_2 := by
  classical
  intro S F _ x v h abv κ hκ I hI s b hb
  obtain ⟨t0, ht0Impl, hmaxt⟩ := Finset.exists_max_image (univ.filter fun t => S.β (.inl t) = S.β (.inl s))
    (fun t => abv (x (I t)) * abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v (Function.update I t b))) ⟨s, by simp⟩
  refine ⟨t0, (Finset.mem_filter.mp ht0Impl).2, ?_⟩
  have hsum := hκ (fun t => (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v (Function.update I t b))
    (abv (x (I t0)) * abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v (Function.update I t0 b)))
    (by positivity) (fun t => by
      split_ifs with hCardBound_14
      · rw [map_mul]
        exact hmaxt t (by simp [← hI t, hCardBound_14])
      · simp only [zero_mul, map_zero]
        positivity)
  rw [← SystemOrderReductionHypotheses_2.mulEqInl_3 S h I s hb, map_mul] at hsum
  rw [mul_comm (abv (x b)), mul_assoc]
  exact hsum

end Arithmetic.TangentFormHeights.ValuationConditionCondition
