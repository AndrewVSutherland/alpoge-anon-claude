import P.EffectiveAbelianVarieties.UniformTorsionBounds.ToGrpOfAdd2
import P.EffectiveAbelianVarieties.UniformTorsionBounds.AlgebraicClosureToRatAlgHom

set_option autoImplicit false

theorem TorsionPoints.P.finrankBound : TorsionPoints.MvPolynomialExpCondition := fun _ e _ hK => ⟨TorsionPoints.P.MeasureSubgroupEquivCondition.r e hK, TorsionPoints.P.MeasureSubgroupEquivCondition.torsionPointsEq_3 e hK⟩
