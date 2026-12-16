import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.ProveClosedDistanceConstraints
import P.ShafarevichVarieties.RegularPluriforms.TransitionMap3
set_option autoImplicit false

namespace ProjectiveVarieties.B

theorem downElimBoundMap : RingsProductRootAdaptData → ProjectiveVarietiesCondition_10 → DerivationAlgebraicNumbersCondition → AlgebraicNumbersIsAlgClosedCondition → CharZeroIsAlgClosedCondition_49 := fun o =>
  evalNeEvalEval.rangeEqIdeal o.smoothHypersurfaces o.hMap_18 o.hMap_13 o.down fun _ _ _ _ _ h => OverExampleTheory.elimBound_3 AlgebraicNumbersImpl h

end ProjectiveVarieties.B
