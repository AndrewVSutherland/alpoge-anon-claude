import P.CurvesOverFunctionFields.LieDerivativeTraces.Gen

namespace Arithmetic.FunctionFieldCurves.Height

open LieDerivativeTraces
open scoped Classical NNReal

theorem matrixIdentityArrGt_5 : ArithmeticConditionMatrixCondition_2 := by
  intro cl matrixIdentity_5 arrGt co _ us L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB x
  obtain ⟨y, hy, y0Impl, matrixIndicatorIdentity⟩ := us L S hB (M.sp x)
  obtain ⟨s, hs, h1, rfl⟩ := matrixIdentity_5.gEqInl L Ω F t ht hg X b S M hM hB 3 (by omega) y hy
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := LeOrderSmulMonomialOneEqTheory.gen cl arrGt co ht hg hM x (by omega) hs h1
  obtain ⟨v1, -, oneMemPow⟩ := (arrGt L Ω F t ht hg X b S M hM).2.2.1 (M.sp x)
  obtain ⟨h2, h3⟩ := hM.value _ _ g1
  have tendstoGtAtTop : M.ratFuncEqTop X (-1) (M.gen X (M.sp x)) (M.sp x).1 ≠ 0 := (hM.toValuationAlgebraMapInjRedData.redIff v1.le).1 v1
  have s0 := ((matrixIdentity_5.skel L S).2.2.1 (M.sp x)).1
  have := CondSuccCondition.cEqOne (h3 x (M.overInProof x)) ((PlaceImpl.valuationIdentityIff_2 _ cl
    (g2 ▸ mul_ne_zero y0Impl (zpow_ne_zero _ tendstoGtAtTop)) h2).2 (by
      rw [PlaceImpl.valuationIdentityIdentity_2 _ cl.unfoldVAdd tendstoGtAtTop s0] at oneMemPow
      rw [cl.unfoldVAdd _ _ _ _ _ y0Impl (pow_ne_zero _ s0), PlaceImpl.orderIdentity_3 _ cl.unfoldVAdd s0] at matrixIndicatorIdentity
      rw [g2, cl.unfoldVAdd _ _ _ _ _ y0Impl (zpow_ne_zero _ tendstoGtAtTop), PlaceImpl.valuationIdentityIdentity _ cl.unfoldVAdd tendstoGtAtTop]
      push_cast at matrixIndicatorIdentity
      omega))
  rw [(co Ω F X x _ (x.evalIdentity_6 cl.ratFunc_3)).2.2.2.2.2.2.1 _ (g1.1 x (M.overInProof x)),
    (continuousLinearMapInProof 0 (by simpa using (coeffIff_2 cl).1 hs x)).2, map_mul, map_zpow₀, zpow_ofNat] at this
  exact ⟨s, hs, h1, this⟩

end Arithmetic.FunctionFieldCurves.Height
