import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open Module LieDerivativeTraces
open scoped Classical NNReal

theorem comapAlgebraMap_3 : ArithmeticCondition_39 := by
  intro submoduleCompletion K L Ω F _ _ _ _ _ _ t ht X b S M hP s W U hs hW hU h
  have hM := K.fill L Ω F t ht X b S M hP
  obtain ⟨r, e, he, hon⟩ := hM.dim s W hs hW
  have em : ∀ j, e j ∈ W := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
  have condInr : ∀ j i, M.v i (e j * s i) ≤ 1 := fun j i =>
    (Finset.le_sup (f := fun i => M.v i (e j * s i)) (Finset.mem_univ i)).trans ((sumBound_8 hon).1 j).le
  have comb : ∀ (l : Fin r → L) i, M.v i ((∑ j, algebraMap L Ω (l j) • e j) * s i) ≤ 1 ∧
      M.red i ((∑ j, algebraMap L Ω (l j) • e j) * s i) = (∑ j, l j • fun i => M.red i (e j * s i)) i := fun l i => by
    have a := fun j => polynomialIdentityEqResidue hM (algebraMapInProof_17 (l j)) (condInr j i)
    simpa only [Finset.sum_mul, smul_mul_assoc, Finset.sum_apply, Pi.smul_apply, fun j => (a j).2] using
      (hM.toValuationAlgebraMapInjRedData.polynomialIdentityEqIsLocalRing Finset.univ _ fun j _ => (a j).1).symm
  have li : LinearIndependent L fun j i => M.red i (e j * s i) := Fintype.linearIndependent_iff.2 fun l hl j => by
    refine (algebraMapInProof_17 (b := b) (l j)).isomorphicImpl ?_
    rw [CondSuccCondition, map_zero, sub_zero]
    refine ((sumBound_8 hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ((Finset.sup_lt_iff (by simp)).2 fun i _ => ?_)
    exact (hM.polynomialIdentityEqZero i _ (comb l i).1).1 ((comb l i).2.trans (congrFun hl i))
  have le : Submodule.span L (Set.range fun j i => M.red i (e j * s i)) ≤ U :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h _ (em j) (condInr j))
  have e1 : finrank Ω (Submodule.span Ω (Set.range e)) ≤ _ :=
    (finrank_range_le_card e).trans (finrank_span_eq_card li).ge
  rw [he] at e1
  refine ⟨e1.trans (Submodule.finrank_mono le), fun h' y hy => ?_⟩
  obtain ⟨l, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1
    ((Submodule.eq_of_le_of_finrank_le le (h'.trans e1)).ge hy)
  exact ⟨_, W.sum_mem fun j _ => W.smul_mem _ (em j), comb l⟩

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
