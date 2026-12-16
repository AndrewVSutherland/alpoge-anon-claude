import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open Module LieDerivativeTraces
open scoped Classical NNReal

theorem groundCondition_10 : GroundCondition_17 := by
  intro submoduleCompletion K L Ω F _ _ _ _ _ _ t ht X b S M hP β n q
  have cl := submoduleCompletion.aevalEqAlgebraMap
  obtain ⟨f2, v1, v2, oneMemPow⟩ := K.rangeEqTop L Ω F t ht X b S M hP β
  have go := fun h => (K.parInProof L Ω F t ht X b S M hP β h).2
  generalize M.gen X β = g at *
  have g0Impl : g ≠ 0 := fun h => by simp [h, EtaleCoordinates.mvPolynomialEqEval_2] at v1
  have e : ∀ i, q * g ^ n = q / X.D (M.z i) ^ n * (g / X.D (M.z i) ^ (-1 : ℤ)) ^ n := fun i => by
    have := zpow_ne_zero n (K.vertex L Ω F t ht X b S M hP i).2.2
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have morGt : ∀ i, M.mvPolynomialEqEval_2 X (-1) i g = 1 → M.v i (q * g ^ n) = M.mvPolynomialEqEval_2 X n i q := fun i h => by
    rw [e i, map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one, EtaleCoordinates.mvPolynomialEqEval_2]
  have s0 := ((K.skel L S).2.2.1 β).1
  have u0 := div_ne_zero (show M.ratFuncEqTop X (-1) g β.1 ≠ 0 from (hP.toValuationAlgebraMapInjRedData.redIff v1.le).1 v1) s0
  refine ⟨morGt _ v1, morGt _ v2, fun q0 x hx => ?_, _, zpow_ne_zero n u0, ?_, fun h => ?_, fun h => ?_⟩
  · rw [cl.unfoldVAdd _ _ _ _ _ q0 (zpow_ne_zero _ g0Impl), x.valuationIdentityIdentity cl.unfoldVAdd g0Impl, f2 x hx]
  · rw [β.2.valuationIdentityIdentity cl.unfoldVAdd u0, oneMemPow, mul_zero]
  · rw [β.2.valuationIdentity_22 cl u0 oneMemPow, β.2.aevalEqC cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 (c := 1) (by simpa using go h),
      one_zpow]
  · rw [e β.1, hP.polynomialIdentityIdentity _ _ _ h (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]), hP.toValuationAlgebraMapInjRedData.redIdentity_6 v1,
      mul_assoc, ← mul_zpow, mul_div_cancel₀ _ s0]
    rfl

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
