import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.MvPolynomialXDifPos

set_option autoImplicit false
namespace UniformPoints.SubsetAdjoinRangeSubsetIffTheory
open Filter SmoothHypersurfaces.EffectiveFormImpl

theorem mvPolynomialEqAeval_2 : UniformPoints.SubringCharZeroCondition_3 := by
  intro E K _ _ Ω _ _ h logLeNatAbs b m p c τ u f ⟨p0, p1, p2, p3Impl, fr, pairIdentity, t0, v, r, comapIffValuation⟩
  classical
  obtain ⟨ψ, a⟩ := existsAtTop_4 h
  obtain ⟨S, ⟨q1Impl, q2Impl, q3Impl, q4Impl, q5, q6⟩, z, o, hSubmoduleIdentity_4, matrixGt_5⟩ := (((a.vEqAlgebraicIndependent fr).and ((a.evalIffFilter pairIdentity).and ((eventually_all.2 fun i => a.evalIffFilter (t0 i)).and
    ((eventually_all.2 fun j => (a.evalIffFilter (r j).1).and (a.arithmeticEqMvPolynomial (u j) (v j))).and ((eventually_all.2 fun j => eventually_all.2 fun i => a.pNeNatDegree ((r j).2 i)).and
      (a.evalEqFderiv comapIffValuation)))))).and (a.aevalIff.and (a.ackMembership.and ((eventually_all.2 fun j => (a.evalLePow (arithmeticEqMvPolynomial (u j) (v j) ^ m) f).and (a.pow (arithmeticEqMvPolynomial (u j) (v j)) m)).and
        (eventually_all.2 fun j => eventually_all.2 fun k => a.factorialBound (arithmeticEqMvPolynomial (u j) (v j) ^ m / f) τ (u j) 1 k))))).exists
  refine logLeNatAbs b m p c (fun i => ψ S (τ i)) (fun j i => ψ S (u j i)) (ψ S f) ⟨p0, p1, p2, p3Impl, q1Impl, q2Impl, q3Impl, fun j i i' => ψ S (v j i i'),
    fun j => ⟨(q4Impl j).2 ▸ (q4Impl j).1, q5 j⟩, ?_⟩
  simp only [matrixGt_5, z, o, fun j => (hSubmoduleIdentity_4 j).1, fun j => (hSubmoduleIdentity_4 j).2, fun j => (q4Impl j).2] at q6
  exact q6

end UniformPoints.SubsetAdjoinRangeSubsetIffTheory
