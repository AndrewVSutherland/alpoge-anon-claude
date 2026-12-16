import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Matrix
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.MinpolyIdentitySubalgebra
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.SmulEqZeroOfLeftDotProductSingle
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.EvalEqZero

set_option autoImplicit false
namespace PureShimura.PadicEtaleCharts.SplitTorusWeights
open PadicFrobenius
variable (w : SubringCountableCondition)
theorem arrIdentity : SiegelModularVarieties.F.SubfieldCountableCondition_2 := SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof
include w
theorem idealQuotientMap : ElimInrBindCondition := etaleLam w (GMemOfEqOfMemTheory.impIsPrime w) (GMemOfEqOfMemTheory.degreeEqPow arrIdentity (GMemOfEqOfMemTheory.impIsPrime w))
theorem matrixIffAddMul : PtsTailGtCondition := GMemOfEqOfMemTheory.idealEqLog w mulNonsingInvIsUnitIffIsUnitDet (GMemOfEqOfMemTheory.comapIdentityCastHom arrIdentity) (GMemOfEqOfMemTheory.degreeEqPow arrIdentity (GMemOfEqOfMemTheory.impIsPrime w))
theorem minpolyIdentitySubalgebra : SubmoduleSystemLogBoundCondition := GMemOfEqOfMemTheory.minpolyIdentitySubalgebra w mulNonsingInvIsUnitIffIsUnitDet (matrixIffAddMul w)
theorem logBound_252 : logBound_19 := logBound_264 w (GMemOfEqOfMemTheory.impIsPrime w) (GMemOfEqOfMemTheory.degreeEqPow arrIdentity (GMemOfEqOfMemTheory.impIsPrime w)) (GMemOfEqOfMemTheory.comapIdentityCastHom arrIdentity) (matrixIffAddMul w) selImpl (PureShimura.PadicEtaleCharts.SplitTorusWeights.isUnitIffIsUnitDetMulVecMulVec arrIdentity)

end PureShimura.PadicEtaleCharts.SplitTorusWeights
