import P.MilnorWoodMethod.RemovableSingularities.MatrixHg
import P.MilnorWoodMethod.BranchedCoverFunctions.MemClosedBallSelfLeTrans
import P.MilnorWoodMethod.CoverReprojections.MonoPullIff
import P.MilnorWoodMethod.BranchedCoverFunctions.MeasureRem
import P.MilnorWoodMethod.CoverReprojections.MeasureBorelize
import P.MilnorWoodMethod.BranchedCoverFunctions.PullSumGt
import P.MilnorWoodMethod.BranchedCoverFunctions.MvPolynomialEval
import P.MilnorWoodMethod.BranchedCoverFunctions.SpaceIdentityToFinset
import P.MilnorWoodMethod.BranchedCoverFunctions.Measure
import P.MilnorWoodMethod.BranchedCoverFunctions.HalfPosHalfLeSelf
import P.MilnorWoodMethod.BranchedCoverFunctions.SpaceIdentityExpBound
import P.MilnorWoodMethod.BranchedCoverFunctions.MeasureMulIdentity
import P.MilnorWoodMethod.BranchedCoverFunctions.MatrixIdentityPowLePowLeft
import P.MilnorWoodMethod.RemovableSingularities.MinDetIdentity
import P.MilnorWoodMethod.BranchedCoverFunctions.BallMembershipLinearMap
import P.MilnorWoodMethod.BranchedCoverFunctions.LastIdentity2
import P.MilnorWoodMethod.RemovableSingularities.SelfOfNhdsValueNonneg
import P.MilnorWoodMethod.BranchedCoverFunctions.RemDenseDistinct
import P.MilnorWoodMethod.CoverReprojections.UnfoldLintegralConstMul
import P.MilnorWoodMethod.BranchedCoverFunctions.MatrixHring
import P.MilnorWoodMethod.BranchedCoverFunctions.EvalIdentityMvPolynomial
import P.MilnorWoodMethod.CoverReprojections.OneNeZeroSucc
import P.MilnorWoodMethod.BranchedCoverFunctions.CompletionIdentity
import P.MilnorWoodMethod.BranchedCoverFunctions.CompletionIdentityFderiv
import P.MilnorWoodMethod.BranchedCoverFunctions.CompletionIdentityTotalDegree
import P.MilnorWoodMethod.RemovableSingularities.Shift
import P.MilnorWoodMethod.RemovableSingularities.BallMemOfPredEq
import P.MilnorWoodMethod.CoverReprojections.SubalgebraBallMvPolynomial
import P.MilnorWoodMethod.BranchedCoverFunctions.ReplaceCharZeroMap
import P.MilnorWoodMethod.BranchedCoverFunctions.MemCoeffMap
import P.MilnorWoodMethod.BranchedCoverFunctions.RemSubalgebraBall

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis

theorem filterInProof_2 : BirationalData where
  completionIdentity := minDetIdentity
  remInProof_3 := selfOfNhdsValueNonneg
  remInProof_2 := isEmptyOrNonemptyInl
  abelianSetting := remSubalgebraBall
  sliceInProof_3 := ballMemOfPredEq
  hMap_31 := replaceCharZeroMap
  remInProof := unfoldLintegralConstMul
  dualInProof_16 := pullSumGt
  liouville := remDenseDistinct
  liouvilleCondition := evalIdentityMvPolynomial
  liouvilleCondition_2 := matrixIdentityPowLePowLeft
  arithmeticCondition_91 := matrixHring
  globalInProof_6 := memCoeffMap
  heightInProof_5 := lastIdentity_8
  bernstein := memClosedBallSelfLeTrans
  oscillation := completionIdentity_8
  pointwise := completionIdentityTotalDegree
  arithmeticCondition_66 := ballMembershipLinearMap
  sliceInProof := measureMulIdentity
  isAlgebraicAdjoin := matrixHg
  derivationIntermediateField := completionIdentityFderiv
  arithmeticCondition_119 := monoPullIff
  arithmeticCondition_79 := measureBorelize
  genusInProof_2 := measureRem
  sliceInProof_4 := subalgebraBallMvPolynomial
  spanBound_3 := oneNeZeroSucc
  arithmeticCondition_132 := spaceIdentityExpBound
  arithmeticCondition_110 := halfPosHalfLeSelf
  arithmeticCondition_64 := spaceIdentityToFinset
  sliceInProof_2 := measureInProof_18
  arithmeticCondition_77 := mvPolynomialEval_25

end Arithmetic.MilnorWood.BranchedCoverAnalysis
