import P.ShafarevichVarieties.SystemsOfHodgeBundles.GeneralPosition
import P.ShafarevichVarieties.SystemsOfHodgeBundles.RangeEqIdeal
set_option autoImplicit false

namespace ProjectiveVarieties.Hodge
theorem projectiveVarieties_10 : NormedRingNormedAlgebraCondition := fun _ _ _ _ _ _ _ _ O P θ θ' => BallSigCondition.rangeEqIdeal O P θ θ'
end ProjectiveVarieties.Hodge
