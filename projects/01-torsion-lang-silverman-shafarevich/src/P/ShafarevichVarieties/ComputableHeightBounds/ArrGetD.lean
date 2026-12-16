import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.EffectiveDefinability.UnpairArr
set_option autoImplicit false

noncomputable section
open EffectiveDefinability.subalgebraInProof_5 MvPolynomial
namespace ProjectiveVarieties.E
def NatIffEqNoneOrEqSomeTheory.mk (v : ℕ → ℕ) (t : ℕ → ℂ) : CardSubMembershipCondition := ⟨v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, fun j => mvPolynomialInProof_42 fun w => NatIffEqNoneOrEqSomeTheory.fractionRingAlgebraMap (v 0) (v 1) (v 2) (v 8) t (.inl (j, w)),
  fun i => NatIffEqNoneOrEqSomeTheory.fractionRingAlgebraMap (v 0) (v 1) (v 2) (v 8) t (.inr (.inl i)), fun i j => NatIffEqNoneOrEqSomeTheory.fractionRingAlgebraMap (v 0) (v 1) (v 2) (v 8) t (.inr (.inr (i, j)))⟩
open NatIffEqNoneOrEqSomeTheory in
theorem logArrMap : LogPairUnpairMoreSearchData → ComputableConditionCondition := by
  intro f P arrGt co E hE
  obtain ⟨L⟩ := f.log
  obtain ⟨G, cG, h⟩ := existsComputableValuationSubring L f.toSchemeBranchSmoothCurveIntegralData f.pairUnpair (fun v t => P (mk v t)) (fun Γ v k E hvImpl hk hE =>
    have q := aevalNeMass f.toSchemeBranchSmoothCurveIntegralData Γ (v · 0) (v · 1) (v · 2) (v · 8) (hvImpl 0) (hvImpl 2)
    arrGt Γ (fun a => mk (v a) (Γ.arr a)) k (hvImpl 1) (hvImpl 2) (hvImpl 3) (hvImpl 4) (hvImpl 5) (hvImpl 6) (hvImpl 7) (hvImpl 8) hk q.1 q.2.1 q.2.2 E hE) (fun v t => co _) hE 9
  refine ⟨G, cG, fun σ ⟨s, N, n, d, a, b, e, T, F, y, g⟩ ⟨l, dg⟩ => ?_⟩
  dsimp only at l dg
  obtain ⟨v, q, k⟩ := h σ (fun i => [σ, s, N, n, d, a, b, e, T].getD i 0) fun i => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega
  have e0 : v 0 = σ := q 0 (by omega)
  have e1 : v 1 = s := q 1 (by omega)
  have e2 : v 2 = N := q 2 (by omega)
  have e3Impl : v 3 = n := q 3 (by omega)
  have e4 : v 4 = d := q 4 (by omega)
  have e5 : v 5 = a := q 5 (by omega)
  have e6 : v 6 = b := q 6 (by omega)
  have e7Impl : v 7 = e := q 7 (by omega)
  have e8 : v 8 = T := q 8 (by omega)
  clear q l
  subst e0 e1 e2 e3Impl e4 e5 e6 e7Impl e8
  obtain ⟨t, rfl, rfl, rfl⟩ := gEqInl L f.toSchemeBranchSmoothCurveIntegralData F dg y g
  exact k t
end ProjectiveVarieties.E
