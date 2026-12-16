import P.PureShimuraBounds.EffectiveWitnesses.MvPolynomialAddBound
import P.SpecialClosureComplexity.AuxiliaryModularForms.PrimrecEqAdd
import P.SpecialClosureComplexity.AuxiliaryModularForms.PolynomialIdentity

set_option autoImplicit false
namespace PureShimuraBounds.NumberFieldFullCondition
theorem addBoundHcoordEach (addBound_2 : PureShimura.MonodromyFramework.BasisDifferentiableCondition) (S : PureShimura.EvenAevalIdentityValuationData) : AlgEtaleCoordinatesCondition S := mvPolynomialAddBound addBound_2 S
theorem submoduleCanonicalHeights (f1 : ThetaFunctions.hcoordEach) (lv : PureShimura.F.CanonicalHeightsImpl) (dimInProof_3 : PureShimura.F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : PureShimura.F.LieValuationPrimesCondition) (c2 : PureShimura.F.C2Impl) (m0 : PureShimura.AdelicGaloisAction.modelInProof_2) (univPiFinset : PureShimura.AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (t1 : PureShimura.CoreConditionSpanInsertCondition)
    (submoduleInProof_36 : PureShimura.AdelicGaloisAction.ValuationPrimesExpSymCondition) (tendstoGtAtTop_2 : PureShimura.AdelicGaloisAction.ExpSymSubgroupCondition) (S : PureShimura.EvenAevalIdentityValuationData) : InrGtCondition S := primrecEqAdd f1 lv dimInProof_3 dimInProof_2 c2 m0 univPiFinset t1 submoduleInProof_36 tendstoGtAtTop_2 S
theorem yEqZero_4 (ty : PureShimura.SpecialClosureComplexity.AevalIdentitySubmoduleSubmodule) (lv : PureShimura.F.CanonicalHeightsImpl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (dimInProof_3 : PureShimura.F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : PureShimura.F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (f3Impl : PureShimura.AdelicGaloisAction.hscalarImpl) (m0 : PureShimura.AdelicGaloisAction.modelInProof_2)
    (k : PureShimura.AdelicGaloisAction.K) (addBound_2 : PureShimura.AdelicGaloisAction.TorsionValuationSubringCondition) (canonicalHeights_4 : PureShimura.AdelicGaloisAction.TypCondition) (pc : PureShimura.AdelicGaloisAction.submoduleInProof_14) (sp : PureShimura.AdelicGaloisAction.MvPolynomialSubgroupCondition) (t1 : PureShimura.AdelicGaloisAction.LieCastCondition) (univPiFinset : PureShimura.AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (S : PureShimura.EvenAevalIdentityValuationData) :
    SubmoduleContainsSpecialLinear_5 S := polynomialIdentity ty lv addBound_3 dimInProof_3 dimInProof_2 mulVecLinArithmeticAction f3Impl m0 k addBound_2 canonicalHeights_4 pc sp t1 univPiFinset S
end PureShimuraBounds.NumberFieldFullCondition
