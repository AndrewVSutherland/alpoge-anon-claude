import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open Module LieDerivativeTraces
open scoped Classical NNReal

theorem submoduleCompletionVertex : GroundCondition_3 := by
  intro submoduleCompletion K nm cn L Ω F _ _ _ _ _ _ t ht hg C b n hn
  have cl := submoduleCompletion.aevalEqAlgebraMap
  obtain ⟨S, M, hM, -⟩ := (nm L Ω F t ht hg C).1 b
  have z0 := fun i => (K.vertex L Ω F t ht C.X b S M hM.pre i).2.2
  have e := fun n hn q hq => (cn L Ω F t ht C.X b S M hM.pre n hn q hq).2
  refine ⟨?_, fun n' hn' q hq q' hq' => ?_⟩
  · obtain ⟨r, q, hq, hon⟩ := hM.dim (fun i => (C.X.D (M.z i) ^ n)⁻¹) (C.X.R n 0)
      (fun h => inv_ne_zero (zpow_ne_zero n (z0 S.pos.some)) (congrFun h _)) (cl.ratFunc_5 _ _ _)
    refine ⟨r, q, hq, fun a => ?_⟩
    rw [← hon a, MvPolynomialDenCondition.ν, e n hn _ (hq ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))]
    simp only [EtaleCoordinates.mvPolynomialEqEval_2, div_eq_mul_inv]
  · have m : q * q' ∈ C.X.R (n + n') 0 := (coeffIff_2 cl).2 fun P =>
      P.leTransInProof (le_of_eq (by simp; ring)) (P.algebraMapInProof_3 cl.unfoldVAdd ((coeffIff_2 cl).1 hq P) ((coeffIff_2 cl).1 hq' P))
    refine ⟨m, ?_⟩
    rw [MvPolynomialDenCondition.ν, MvPolynomialDenCondition.ν, MvPolynomialDenCondition.ν, e _ (by omega) _ m, e n hn q hq, e n' hn' q' hq']
    refine Finset.sup_le fun i hi => ?_
    rw [EtaleCoordinates.mvPolynomialEqEval_2, zpow_add₀ (z0 i), mul_div_mul_comm, map_mul]
    exact mul_le_mul' (Finset.le_sup (f := fun i => M.mvPolynomialEqEval_2 C.X n i q) hi)
      (Finset.le_sup (f := fun i => M.mvPolynomialEqEval_2 C.X n' i q') hi)

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
