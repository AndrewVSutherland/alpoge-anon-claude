import P.PointedCurveHeights.FunctionFieldModels.AdjoinIntegralClosure2
import P.PointedCurveHeights.FunctionFieldModels.FMemSubmodule

noncomputable section

open Module Filter IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace Arithmetic.MilnorWood.Field

theorem proveClosedDistanceConstraintsMap : ValuationSubringIdealCondition_2 := by
  intro k K _ _ _ _ φ hφ hfin
  have := isPrincipalIdealRingAdjoin hφ
  have hR := adjoinIntegralClosure_3 hφ
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k {φ}) K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := k⟮φ⟯)).2 inferInstance
  refine ⟨hR, ?_, fun f => ?_, valuationLeMax φ, fun f hf => fMemSubmodule_12 ?_ hf⟩
  · have := IsNoetherianRing.of_finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)
    have := Ring.DimensionLEOne.integralClosure (Algebra.adjoin k {φ}) K
    have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := Algebra.adjoin k {φ}) k⟮φ⟯ (L := K)
    exact {}
  · obtain ⟨c, hc, h⟩ := (halg.isAlgebraic f).exists_integral_multiple
    exact ⟨c, c.2, by simpa using hc, h⟩
  · rintro rfl
    exact hφ isAlgebraic_zero

end Arithmetic.MilnorWood.Field
