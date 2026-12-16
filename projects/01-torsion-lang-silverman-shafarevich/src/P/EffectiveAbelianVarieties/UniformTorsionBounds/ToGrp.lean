import P.EffectiveAbelianVarieties.UniformTorsionBounds.ToGrpOfAdd2
import P.EffectiveAbelianVarieties.UniformTorsionBounds.PullbackGrp

set_option autoImplicit false

theorem TorsionPoints.P.up : TorsionPoints.LieFinrankCondition := fun _ _ A _ => TorsionPoints.P.MonoidalCategoryCompMulTheory.up _ (by simp [AbelianSetting.specMap]) A.toGrp
