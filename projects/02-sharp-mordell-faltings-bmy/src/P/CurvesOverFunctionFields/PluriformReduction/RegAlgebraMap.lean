import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open Module LieDerivativeTraces
open scoped Classical NNReal

theorem regAlgebraMap : EndConditionCondition_2 := by
  intro cl k F _ _ _ _ E Z γ c hγ hd
  have reg : ∀ P ∈ Z, ∀ q : pImpl k E, P.oneLeFinrank 0 (q.1 * γ P) := fun P h q => by
    simpa using P.algebraMapInProof_3 cl.unfoldVAdd ((cl.placeCondition _ _ _ _).1 q.2 P) (Or.inr (hγ P h).2.ge)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : pImpl k E →ₗ[k] Z → k, ∀ q P, Φ q P = P.1.val (q * γ P) := ⟨
    { toFun := fun q P => P.1.val (q * γ P)
      map_add' := fun q q' => funext fun P => by
        simpa [add_mul] using P.1.addNePadicValRat cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 (reg P P.2 q) (reg P P.2 q')
      map_smul' := fun a q => funext fun P => by simpa using P.1.algebraMapIdentity_12 cl a (reg P P.2 q) }, fun _ _ => rfl⟩
  have dg : EqnLocallyOpensToBaseData.asIdealEqP (E - ∑ x ∈ Z, Finsupp.single x 1) = E.asIdealEqP - Z.card := by
    rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.asIdealEqP.eq_1 (∑ x ∈ Z, _), Finsupp.sum_finsetSum_index (by simp) (by simp) |>.symm]
    simp
  have := cl.ratFunc_5 k F E
  have := cl.ratFunc_5 k F (E - ∑ x ∈ Z, Finsupp.single x 1)
  have e1 := Φ.finrank_range_add_finrank_ker
  have e2 := Submodule.finrank_mono (show (LinearMap.ker Φ).map (pImpl k E).subtype ≤
      pImpl k (E - ∑ x ∈ Z, Finsupp.single x 1) by
    rintro _ ⟨q, hq, rfl⟩
    refine (cl.placeCondition _ _ _ _).2 fun P => ?_
    rw [Finsupp.sub_apply, finsuppIdentity_20]
    split_ifs with h
    · refine (eq_or_ne q.1 0).imp_right fun q0 => ?_
      have := (P.iffAlgebraMap cl (reg P h q)).1 ((hΦ q ⟨P, h⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hq) _))
      rw [P.valuationIdentityIff (mul_ne_zero q0 (hγ P h).1), cl.unfoldVAdd k F P _ _ q0 (hγ P h).1, (hγ P h).2] at this
      change _ ≤ P.valuationIdentity q.1
      omega
    · simpa using (cl.placeCondition _ _ _ _).1 q.2 P)
  rw [Submodule.finrank_map_subtype_eq] at e2
  have e3Impl := cl.ratFunc_10 k F E (by omega)
  have e4 := cl.ratFunc_10 k F (E - ∑ x ∈ Z, Finsupp.single x 1) (by omega)
  have e5 := (LinearMap.range Φ).finrank_le
  obtain ⟨q, hq⟩ := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range Φ) (by
    rw [finrank_pi, Fintype.card_coe] at e5 ⊢
    omega)) fun P => c P
  exact ⟨q, q.2, fun P h => (hΦ q ⟨P, h⟩).symm.trans (congrFun hq _)⟩

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
