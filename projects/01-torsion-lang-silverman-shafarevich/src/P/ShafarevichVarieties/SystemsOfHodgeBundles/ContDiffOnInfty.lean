import P.ShafarevichVarieties.SystemsOfHodgeBundles.GeneralPosition
import P.ShafarevichVarieties.SystemsOfHodgeBundles.DifferentiableOnContDiffOn
set_option autoImplicit false

namespace ProjectiveVarieties.Hodge

theorem contDiffOnInfty : NormedAddCommGroupNormedSpace_18 := fun _ _ _ _ _ _ _ _ f _ o d => contDiffOn_infty.2 fun n => A0Impl.differentiableOnContDiffOn o n f d

end ProjectiveVarieties.Hodge
