import P.CurvesOverFunctionFields.LieDerivativeTraces.FinrankEqGenus
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

theorem matrixIdentityArrGt_7 : LamConditionCondition := by
  intro matrixIdentity_5 arrGt pderivGt L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn r q hq hon
  have idealSpan_2 : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have submoduleMatrix_20 : ∀ j i, M.mvPolynomialEqEval_2 X n i (q j) ≤ 1 := fun j =>
    (univBound hM arrGt ht hg (by omega) (idealSpan_2 j) 1).1 ((sumBound_8 hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, CondSuccCondition b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    sumIdentity_92 hM (n := n) (i := i) Finset.univ fun j _ => etaleCoordinatesSmulDivAssocLe hM (h j) (submoduleMatrix_20 j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (algebraMapInProof_17 (b := b) (l j)).isomorphicImpl ?_
    rw [CondSuccCondition, map_zero, sub_zero]
    refine ((sumBound_8 hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(arrGt L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (idealSpan_2 l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => algebraMapInProof_17 _) i
    exact (hM.polynomialIdentityEqZero i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [pushEqZero] using ((arrGt L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (idealSpan_2 j) (submoduleMatrix_20 j)
  · obtain ⟨s, hs, h1, rfl⟩ := matrixIdentity_5.gEqInl L Ω F t ht hg X b S M hM hB n hn y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((pderivGt L Ω F t ht hg X b S M hM).1 _).1 (((sumBound_8 hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
