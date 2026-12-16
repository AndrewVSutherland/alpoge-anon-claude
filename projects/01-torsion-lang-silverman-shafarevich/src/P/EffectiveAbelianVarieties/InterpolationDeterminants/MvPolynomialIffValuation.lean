import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.InterpolationDeterminants.AlgebraicClosureAbsNorm
set_option autoImplicit false

theorem CanonicalHeights.P.mvPolynomialIffValuation (he : CanonicalHeights.supportMonomial_2) : CanonicalHeights.ValuationSubringComapCondition := by
  intro ι _ k x fd m
  obtain ⟨N, a, b, c⟩ := CanonicalHeights.P.MatrixSubmoduleArithmeticAction.rangeEqIdeal k (CanonicalHeights.ackMembership x) none rfl (fun o => o.rec k.one_mem m) CanonicalHeights.ht fun F _ _ => he (Option ι) F
  exact ⟨N, a, b, fun v n u i => c v n u (some i)⟩
