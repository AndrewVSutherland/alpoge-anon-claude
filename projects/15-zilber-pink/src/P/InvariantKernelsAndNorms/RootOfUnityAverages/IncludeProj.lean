import P.PureShimuraVarieties.HermitianSymmetricDomains.PullIffSubring
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MvPolynomialIdentity
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.TraceSumGet
import P.InvariantKernelsAndNorms.RootOfUnityAverages.ApplyNonnegMapSubLeAdd
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MapSmulEqMulMapAddLeAdd
import P.InvariantKernelsAndNorms.RootOfUnityAverages.PosSemidefEqZeroOrPos
import P.InvariantKernelsAndNorms.RootOfUnityAverages.Factorial
import P.InvariantKernelsAndNorms.RootOfUnityAverages.TorsionPoints2
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SummableOfSumLeSqrtNonneg
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.Adjugate
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.CardFactorial
import P.InvariantKernelsAndNorms.RootOfUnityAverages.IsOpenIsOpenLt
import P.InvariantKernelsAndNorms.RootOfUnityAverages.IsHermitianConjTransposeEq
import P.InvariantKernelsAndNorms.RootOfUnityAverages.RedMap
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.MatrixCondition
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SubgroupCarrier
import P.InvariantKernelsAndNorms.RootOfUnityAverages.TorsionPoints
import P.InvariantKernelsAndNorms.RootOfUnityAverages.ExpRange
import P.InvariantKernelsAndNorms.WeightFiltrations.SubmonoidValuePos
import P.InvariantKernelsAndNorms.WeightFiltrations.UncurryCastEqZero
import P.InvariantKernelsAndNorms.WeightFiltrations.SpanIdentityMatrix
import P.InvariantKernelsAndNorms.RootOfUnityAverages.NoneAbsSub
import P.InvariantKernelsAndNorms.WeightFiltrations.LieSkewOfIsCompl
import P.InvariantKernelsAndNorms.FundamentalDomains.SmulLieLieSmul
import P.InvariantKernelsAndNorms.WeightFiltrations.TendstoComap
import P.InvariantKernelsAndNorms.WeightFiltrations.CanonicalHeights
import P.InvariantKernelsAndNorms.WeightFiltrations.MvPolynomialIffAeval
import P.InvariantKernelsAndNorms.RootOfUnityAverages.StarMatrixMulVec
import P.InvariantKernelsAndNorms.RootOfUnityAverages.ExistsMemPtsSubMembership
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MulEqDiagonal
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MulEqZero
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MulVecMulVecTraceSum
import P.InvariantKernelsAndNorms.RootOfUnityAverages.DslopeMemBallSelf
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MeasurableMatrixMul
import P.InvariantKernelsAndNorms.RootOfUnityAverages.PolynomialIdentity
import P.InvariantKernelsAndNorms.RootOfUnityAverages.Dense
import P.InvariantKernelsAndNorms.RootOfUnityAverages.BijectiveIdentity
import P.InvariantKernelsAndNorms.RootOfUnityAverages.RepeatDec
import P.InvariantKernelsAndNorms.RootOfUnityAverages.DifferentiableOnBallCondition

set_option autoImplicit false
namespace PureShimura.AlgebraicCoordinates.ForAllDataInProof
open InvariantKernel

structure MatrixDecData : Prop where
  cn : AutomorphicForms.BasisAevalIdentityCondition
  addBound_2 : MonodromyFramework.BasisDifferentiableCondition
  minpolyIdentity : MonodromyFramework.CharZeroCardCondition
  comapIffValuation : AutomorphicForms.IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction
  addBound_3 : F.LieSubmoduleCondition
  fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition
  l2Impl : SiegelModularVarieties.TendstoFilterCondition
  cardIdentityEqZero : ChevalleyGroups.CharZeroSubmoduleCondition_2
  derivationCondition_2 : PureShimura.E.DerivationCondition
variable (o : MatrixDecData)
include o
theorem algebraicIndependentEqZero : FlipClosedCondition := A.algebraicIndependentEqZero o.cn o.addBound_2
theorem kroneckerMapEqTrace : ModelClosedConditionCondition := A.pullIffSubring o.cn o.addBound_2
theorem ackBound : PrimrecPrimrecRelCondition_2 := SupportMonomialDegCondition.ackBound (kroneckerMapEqTrace o)
theorem uniformPoints_6 : ValuationSubringOverCondition_3 := SupportMonomialDegCondition.uniformPoints_6 (kroneckerMapEqTrace o)
theorem computableGtTail : matrixCondition_8 := torsionPointsFactorial (kroneckerMapEqTrace o) (ackBound o) posSemidefEqZeroOrPos
theorem evalBoundInProof : W.AnalyticOnNhdSubringCondition := torsionPoints_16 (kroneckerMapEqTrace o) (ackBound o) (uniformPoints_6 o)
theorem powUnboundedOfOneLtOneLtTwo : CardMatrixConditionCondition := U.powUnboundedOfOneLtOneLtTwo o.fractionRingAlgebraMap o.l2Impl cardFactorial_14
theorem addBoundMinpolyIdentity_2 : SubsemiringDepMatrixCondition := U.addBoundMinpolyIdentity_2 (powUnboundedOfOneLtOneLtTwo o)
theorem mulEqSubring : MatrixLieCondition := InvariantKernel.H.mulEqSubring (powUnboundedOfOneLtOneLtTwo o) U.mulPosCastPos isOpenIsOpenLt_2
theorem mvPolynomialIffAeval : ClosureRangeCondition := InvariantKernel.H.mvPolynomialIffAeval o.addBound_2 o.minpolyIdentity o.comapIffValuation (ackBound o)
theorem mapMapEvalEq : FixedLocusForms.ContainsSpecialLinearAevalIff := FixedLocusForms.Bc.mapMapEvalEq (ackBound o) NumberFieldLamCondition.existsMemPtsSubMembership
theorem mulEqZero : W.PolynomialEvalCondition := InvariantKernel.E.mulEqZero (algebraicIndependentEqZero o) (kroneckerMapEqTrace o) A.mvPolynomialIdentity_8 (ackBound o) (uniformPoints_6 o) (redMap o.fractionRingAlgebraMap o.l2Impl) (InvariantKernel.E.isMaximalIffAlgebraMap A.mvPolynomialIdentity_8 isHermitianConjTransposeEq) NumberFieldLamCondition.existsMemPtsSubMembership
theorem mulIdentityPolynomialIdentity : FixedLocusForms.ForAllDataMatrixCondition_3 := FixedLocusForms.hbcInProof (algebraicIndependentEqZero o) (kroneckerMapEqTrace o) A.qDvdG (mulEqZero o) (mapMapEvalEq o) FixedLocusForms.Bc.mulIdentity_8
theorem polynomialIdentity_2 : W.SubmoduleIsSaturatedCondition := SupportMonomialCondition_2.polynomialIdentity_2 o.cn (algebraicIndependentEqZero o) (kroneckerMapEqTrace o) A.mvPolynomialIdentity_8 (ackBound o) (uniformPoints_6 o) tendstoPowConstMulConstPowOfAbsLt
  (SupportMonomialCondition_2.proj o.cn o.addBound_2 (algebraicIndependentEqZero o) (kroneckerMapEqTrace o) A.mvPolynomialIdentity_8 (ackBound o) (uniformPoints_6 o) haveIInProof_2 (torsionPoints_10 (kroneckerMapEqTrace o) A.mvPolynomialIdentity_8 (ackBound o) posSemidefEqZeroOrPos))
variable (fromBlocksEqZero : MemPtsSubMembershipCondition)
include fromBlocksEqZero
theorem mulIdentity_5 : ConeCondition := matrixCondition_43 o.cn o.addBound_2 (kroneckerMapEqTrace o) (ackBound o) (computableGtTail o) fromBlocksEqZero
theorem bijectiveIdentity : SubmoduleMatrixAlgebraicCondition := M.bijectiveIdentity (kroneckerMapEqTrace o) A.mvPolynomialIdentity_8 (ackBound o) fromBlocksEqZero (ArithmeticBoundConditionCondition.withLpEqStar A.mvPolynomialIdentity_8).1 (algebraicIndependentEqZero o) A.qDvdG o.fractionRingAlgebraMap o.l2Impl (M.denseInProof_3 A.mvPolynomialIdentity_8 o.cardIdentityEqZero) o.derivationCondition_2 (U.integralIdentity (powUnboundedOfOneLtOneLtTwo o))
omit o in
theorem evalGtAddBound : SubsemiringDepAevalIffCondition_2 := U.evalGtAddBound fromBlocksEqZero adjugateInProof SupportMonomialDegCondition.evalGt
theorem constOfNotNot : FlipConditionCondition_2 := FixedLocusForms.V.addBoundDec o.cn o.addBound_3 (kroneckerMapEqTrace o) (ackBound o) (addBoundMinpolyIdentity_2 o) (U.logLeFinrank fromBlocksEqZero) (mulEqSubring o) (evalBoundInProof o) (mulIdentity_5 o fromBlocksEqZero) (evalGtAddBound fromBlocksEqZero)
theorem subringEqOne : EvalExpCondition := FixedLocusForms.V.addBoundDec_2 o.cn o.addBound_3 (kroneckerMapEqTrace o) (ackBound o) (addBoundMinpolyIdentity_2 o) (U.logLeFinrank fromBlocksEqZero) (mulEqSubring o) (evalBoundInProof o) (mulIdentity_5 o fromBlocksEqZero) A.mvPolynomialIdentity_8 (bijectiveIdentity o fromBlocksEqZero) (evalGtAddBound fromBlocksEqZero) (mapMapEvalEq o)
theorem constInProof_6 : FixedLocusForms.IsNoetherianRingSubmoduleCondition := FixedLocusForms.V.constAddBound_3 o.cn o.addBound_3 (kroneckerMapEqTrace o) (ackBound o) (addBoundMinpolyIdentity_2 o) (U.logLeFinrank fromBlocksEqZero) (mulEqSubring o) (evalBoundInProof o) (mulIdentity_5 o fromBlocksEqZero) A.mvPolynomialIdentity_8 (bijectiveIdentity o fromBlocksEqZero)
theorem low : FixedLocusForms.SubMembershipMatrixCondition := FixedLocusForms.V.mulEqZero_3 o.cn (kroneckerMapEqTrace o) (ackBound o) (uniformPoints_6 o) FixedLocusForms.triImpl (addBoundMinpolyIdentity_2 o) (U.logLeFinrank fromBlocksEqZero) (mulEqSubring o) (evalBoundInProof o) (mulIdentity_5 o fromBlocksEqZero) (mulIdentityPolynomialIdentity o) (mapMapEvalEq o)

end PureShimura.AlgebraicCoordinates.ForAllDataInProof
