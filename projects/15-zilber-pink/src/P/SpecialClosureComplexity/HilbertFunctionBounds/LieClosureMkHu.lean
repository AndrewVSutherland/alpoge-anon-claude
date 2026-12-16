import Mathlib
import P.SpecialClosureComplexity.HilbertFunctionBounds.RangeTotalDegree
import P.SpecialClosureComplexity.HilbertFunctionBounds.FullEqSingle

set_option autoImplicit false

namespace PureShimura.SpecialClosureComplexity

theorem lieClosureMkHu_2 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : PureShimura.F.LieClosureCondition) (mkHu : PureShimura.F.CardMvPolynomialCondition) (re : SubmoduleIsHomogeneousCondition) (bs : AdelicGaloisAction.BSImpl) (S : EvenAevalIdentityValuationData) : DetRankCondition S :=
  lieClosureMkHu_3 S auImpl lieClosure mkHu (CastIteTraceOneTheory.fullEqSingle re bs)

end PureShimura.SpecialClosureComplexity
