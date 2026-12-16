import P.SiegelModularVarieties.PureShimuraAssembly.SumsTailGt
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.EnvTop

set_option autoImplicit false
namespace GivenLeafTheory
open PureShimura

def T2Impl : Prop := ∀ _ : Unit, CardDimCondition
theorem spanIff (h : IdealMvPolynomialCondition_12.TopSubmoduleMatrixCondition) (lieClosure : F.LieClosureCondition) (ch : E.EqvSymCondition) (pl : ToMonoidHomUnderTheory.ValuationSubringComapCondition) (en : Top.MatrixSubmoduleCondition_3) (traceEqSum : SpecialPointFrobenius.CanonicalHeightsSubgroupZMod) (S : EvenAevalIdentityValuationData) (env : PadicFrobenius.TopSubgroupCondition S) : T2Impl :=
  fun _ => IdealMvPolynomialCondition_12.top h lieClosure ch pl en traceEqSum ⟨S, env⟩

end GivenLeafTheory
