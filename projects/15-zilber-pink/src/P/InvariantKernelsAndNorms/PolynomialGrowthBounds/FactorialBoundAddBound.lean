import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeffGt
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.MvPolynomialSubringCondition
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.DetMatrixPowBound
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.NormIffMulPos
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.DepGtNormIff
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.FactorialBound
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.FactorialBoundCutMap
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
namespace PureShimura.AevalIdentityDenseConditionCondition
open InvariantKernel FixedLocusForms
theorem factorialBoundAddBound (lv : PureShimuraBounds.SizeBounds.EtaleCoordinatesIsOpenCondition) (a2 : SiegelModularVarieties.submoduleMatrix_4) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (addBound_3 : F.LieSubmoduleCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (mu : MvPolynomialSubringCondition_5) (up : MvPolynomialTopCondition_31) (normIff : MvPolynomialSubringCondition_7)
    (topIdentity_2 : U.MvPolynomialSubringCondition_12) (detMatrix : MatrixSubringCondition_2) (valueEqZero_48 : ContainsSpecialLinearCondition_2) (s1 : MvPolynomialTopCondition_44) (subringEqOne : MvPolynomialTopCondition_29) (rangeLeStar : ModCastBetaReduceTheory.MvPolynomialTopCondition_63) (existsCastSubmatrix : FixedLocusForms.MvPolynomialTopCondition_74) (fg : SubringCondition_3) (mulNonsingInvCancelLeftDetSmul : SubsemiringDepMatrixCondition_6) (expMemC_2 : MatrixSubringCondition_12)
    (addBoundMvPolynomial : MvPolynomialSubringCondition_10) (withLpEqStar : FixedLocusForms.SubsemiringDepCoprimeCondition) (evalIdentity_61 : AddSubgroupMatrixCondition_7) (maxNumInProof : MatrixSubringCondition_18) (onePosOneMul_2 : MatrixSubringCondition_16) (polynomialMvPolynomial : AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_9) (inlIdentity_10 : AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_13) (dvdOfMulRightDvdDvdOfMulLeftDvdMap : AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_11) : AevalIdentityDenseConditionCondition.MvPolynomialTopCondition_38 :=
  have factorialBound_4 := ModCastBetaReduceTheory.H.detMatrixPowBound cn addBound_2 addBound_3 rangeLeStar detMatrix subringEqOne existsCastSubmatrix
  ModCastBetaReduceTheory.H.factorialBoundCutMap (Ab.H.evalIdentityMatrixGt mulNonsingInvCancelLeftDetSmul expMemC_2 addBoundMvPolynomial cn mu withLpEqStar evalIdentity_61 maxNumInProof onePosOneMul_2 inlIdentity_10 dvdOfMulRightDvdDvdOfMulLeftDvdMap (FiniteDimensionalCardInjAckData.H.depGtNormIff lv a2 addBound_3 cn subringInProof_501 mu polynomialMvPolynomial up normIff topIdentity_2 detMatrix valueEqZero_48 s1)
    (ModCastBetaReduceTheory.H.normIffMulPos_2 l2Impl addBound_3 mu up normIff fg detMatrix subringEqOne factorialBound_4 W.LtPowSelfAddOneLeExpTheory.H.factorialBound_26)) factorialBound_4
end PureShimura.AevalIdentityDenseConditionCondition
