import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.MaxFactorial
import P.SiegelModularVarieties.EtaleCoordinates.SymHC
import P.SiegelModularVarieties.EtaleCoordinates.MaxIdentityPairIdentity
import P.SiegelModularVarieties.UniformizingMaps.MatrixSubalgebraSubmoduleSymDataField
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleMatrix3
import P.SiegelModularVarieties.EtaleCoordinates.PolynomialMvPolynomialCondition2Congr
import P.SiegelModularVarieties.SiegelSpaceAction.ArithmeticAction
import P.SiegelModularVarieties.SiegelSpaceAction.AnalyticAtAnalyticAt
import P.SiegelModularVarieties.SiegelSpaceAction.Polynomial
import P.SiegelModularVarieties.SiegelSpaceAction.HuPairIdentity
import P.SiegelModularVarieties.EtaleCoordinates.MemBallSelfToFun
import P.SiegelModularVarieties.EtaleCoordinates.SubmodulePushNeg
import P.SiegelModularVarieties.EtaleCoordinates.LieSubalgebraIff
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleSpanInduction
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleMemInf
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleExistsIsCompl
import P.SiegelModularVarieties.EtaleCoordinates.ToFunOfReal
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleSubSelf
import P.SiegelModularVarieties.EtaleCoordinates.ConstantZero
import P.SiegelModularVarieties.EtaleCoordinates.HchainDeriv
import P.SiegelModularVarieties.EtaleCoordinates.SubringIdentitySingle
import P.SiegelModularVarieties.EtaleCoordinates.CardBoundMaps
import P.SiegelModularVarieties.EtaleCoordinates.HbasisSubmodule
import P.SiegelModularVarieties.EtaleCoordinates.HDrestrict
import P.SiegelModularVarieties.EtaleCoordinates.IdealIdentitySym
import P.SiegelModularVarieties.EtaleCoordinates.ElimProdSumType
import P.SiegelModularVarieties.SiegelSpaceAction.DenSym
import P.SiegelModularVarieties.SiegelSpaceAction.PolynomialDerivative
import P.SiegelModularVarieties.SiegelSpaceAction.MvPolynomialEval
import P.SiegelModularVarieties.SiegelSpaceAction.ElimFiniteSubcoverMemI
import P.SiegelModularVarieties.SiegelSpaceAction.ConnectedComponentInSubsetMem
import P.SiegelModularVarieties.SiegelSpaceAction.IdealConditionMatrix
import P.SiegelModularVarieties.SiegelSpaceAction.ToFunBlockDiagonal
import P.SiegelModularVarieties.SiegelSpaceAction.MulIdentityOfReal
import P.SiegelModularVarieties.SiegelSpaceAction.SymOfApply
import P.SiegelModularVarieties.SiegelSpaceAction.ArithmeticActionSym
import P.SiegelModularVarieties.SiegelSpaceAction.SymPosDef
import P.SiegelModularVarieties.SiegelSpaceAction.IdealConditionHopen
import P.SiegelModularVarieties.SiegelSpaceAction.SubmoduleMatrix
import P.SiegelModularVarieties.SiegelSpaceAction.IsHermitianIsHermitian
import P.SiegelModularVarieties.SiegelSpaceAction.HtLeAntisymm
import P.SiegelModularVarieties.SiegelSpaceAction.Subgroup
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleBasisOfPid
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionHopen
import P.SiegelModularVarieties.EtaleCoordinates.HSAnalyticAt
import P.SiegelModularVarieties.EtaleCoordinates.MvPolynomialEval2
import P.SiegelModularVarieties.EtaleCoordinates.MvPolynomialEval
import P.SiegelModularVarieties.EtaleCoordinates.HpSubmodule
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleMatrix2
import P.SiegelModularVarieties.EtaleCoordinates.TSubCoeff
import P.SiegelModularVarieties.EtaleCoordinates.CoordsSubalgebra
import P.SiegelModularVarieties.EtaleCoordinates.ElimCondition
import P.SiegelModularVarieties.EtaleCoordinates.FractionRingMvPolynomial
import P.SiegelModularVarieties.EtaleCoordinates.FderivGt
import P.SiegelModularVarieties.EtaleCoordinates.ExistsBallAnalyticOnNhdMetric
import P.SiegelModularVarieties.EtaleCoordinates.MvPolynomialTotalDegreeCondition2Comp
import P.SiegelModularVarieties.EtaleCoordinates.MemSubmodule
import P.SiegelModularVarieties.EtaleCoordinates.PowBound
import P.SiegelModularVarieties.EtaleCoordinates.IdealIdentityDet
import P.SiegelModularVarieties.EtaleCoordinates.UnfoldIdealIdentity
import P.SiegelModularVarieties.EtaleCoordinates.OfRealAmMapMatrix
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleMatrix
import P.SiegelModularVarieties.EtaleCoordinates.EqEmptyOrNonemptyLoc
import P.SiegelModularVarieties.EtaleCoordinates.HcoordEach
import P.SiegelModularVarieties.SiegelSpaceAction.HsurjHball
import P.SiegelModularVarieties.EtaleCoordinates.EvalSpanBound
import P.SiegelModularVarieties.EtaleCoordinates.HcardCard
import P.SiegelModularVarieties.EtaleCoordinates.LieAlgebraSymplectic
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ExpSummable
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymGtSymDistinct
import P.SiegelModularVarieties.EtaleCoordinates.InrSummable
import P.SiegelModularVarieties.EtaleCoordinates.ContinuousOnUnivContinuousOn
import P.SiegelModularVarieties.EtaleCoordinates.CarrierMulMem
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionGam
import P.SiegelModularVarieties.EtaleCoordinates.InrIntermediateField
import P.SiegelModularVarieties.EtaleCoordinates.OverSpecHv
import P.SiegelModularVarieties.EtaleCoordinates.HrestInrSubmodule
import P.SiegelModularVarieties.EtaleCoordinates.SpanUnivDen
import P.SiegelModularVarieties.EtaleCoordinates.HstabCard
import P.SiegelModularVarieties.EtaleCoordinates.LocHcard
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleSpanBound
import P.SiegelModularVarieties.EtaleCoordinates.IsDomainMvPolynomial
import P.SiegelModularVarieties.EtaleCoordinates.InlInr
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem sMemEval : SiegelModularVarieties.SequenceOfBlowupsCondition.Core where
  u1 := SiegelModularVarieties.SequenceOfBlowupsCondition.hfInProof
  primrecGtUnpair := SiegelModularVarieties.SequenceOfBlowupsCondition.analyticAtInProof_6
  j1Impl := SiegelModularVarieties.SequenceOfBlowupsCondition.mulIdentityOfReal
  j2Impl := SiegelModularVarieties.SequenceOfBlowupsCondition.symOfApply
  exactsSubmoduleIdentity := SiegelModularVarieties.SequenceOfBlowupsCondition.arithmeticActionSym
  hValuationSubringGtPowerSeries := SiegelModularVarieties.SequenceOfBlowupsCondition.symPosDef
  hPowerSeriesGt := SiegelModularVarieties.SequenceOfBlowupsCondition.idealConditionHopen
  sumBound := SiegelModularVarieties.SequenceOfBlowupsCondition.idealConditionMatrix
  hsum := SiegelModularVarieties.SequenceOfBlowupsCondition.toFunBlockDiagonal
  comapIdentityLeMul := SiegelModularVarieties.SequenceOfBlowupsCondition.isHermitianIsHermitian
  k1Impl := SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_62
  coreInProof_48 := SiegelModularVarieties.SequenceOfBlowupsCondition.mulGt_7
  k2Impl := SiegelModularVarieties.SequenceOfBlowupsCondition.htLeAntisymm
  coreInProof_51 := SiegelModularVarieties.SequenceOfBlowupsCondition.huPairIdentity
  k3 := SiegelModularVarieties.SequenceOfBlowupsCondition.subgroupInProof_51
  c0 := SiegelModularVarieties.SequenceOfBlowupsCondition.analyticAtAnalyticAt
  coreInProof_23 := SiegelModularVarieties.SequenceOfBlowupsCondition.hleftInProof
  coreInProof_58 := SiegelModularVarieties.SequenceOfBlowupsCondition.polynomialDerivative_2
  coreInProof_50 := SiegelModularVarieties.SequenceOfBlowupsCondition.mvPolynomialEval_7
  coreInProof_20 := SiegelModularVarieties.SequenceOfBlowupsCondition.elimFiniteSubcoverMemI
  c1 := SiegelModularVarieties.SequenceOfBlowupsCondition.denSym
  coreInProof_10 := SiegelModularVarieties.SequenceOfBlowupsCondition.isPathConnectedIsConnected
  coreInProof_11 := SiegelModularVarieties.SequenceOfBlowupsCondition.connectedComponentInSubsetMem
  powBoundLeTrans := SiegelModularVarieties.SequenceOfBlowupsCondition.H.isPreconnectedLoc
  coreInProof_9 := SiegelModularVarieties.SequenceOfBlowupsCondition.H.hconnKey
  analyticOnNhdInProof_2 := SiegelModularVarieties.SequenceOfBlowupsCondition.H.memBallSelfSwap
  analyticOnNhdInProof_3 := SiegelModularVarieties.SequenceOfBlowupsCondition.H.haveIConvex
  coreInProof_29 := SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleBasisOfPid
  coreInProof_33 := SiegelModularVarieties.SequenceOfBlowupsCondition.idealConditionHopen_2
  coreInProof_55 := SiegelModularVarieties.SequenceOfBlowupsCondition.locInProof_24
  coreInProof_56 := SiegelModularVarieties.SequenceOfBlowupsCondition.mvPolynomialEval_13
  coreInProof_49 := SiegelModularVarieties.SequenceOfBlowupsCondition.mvPolynomialEval_12
  coreInProof_47 := SiegelModularVarieties.SequenceOfBlowupsCondition.hpSubmodule
  coreInProof_32 := SiegelModularVarieties.SequenceOfBlowupsCondition.memBallSelfToFun
  coreInProof_36 := SiegelModularVarieties.SequenceOfBlowupsCondition.submodulePushNeg
  coreInProof_8 := SiegelModularVarieties.SequenceOfBlowupsCondition.lieSubalgebraIff
  coreInProof_16 := SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleSpanInduction_3
  a3 := SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMemInf
  coreInProof_41 := SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleExistsIsCompl
  coreInProof_44 := SiegelModularVarieties.SequenceOfBlowupsCondition.toFunOfReal
  ackBound_2 := SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleSubSelf
  n0 := SiegelModularVarieties.SequenceOfBlowupsCondition.R.inlInr_30
  n1 := SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_43
  coreInProof_15 := SiegelModularVarieties.SequenceOfBlowupsCondition.tSubCoeff
  coreInProof_18 := SiegelModularVarieties.SequenceOfBlowupsCondition.coordsSubalgebra
  elimCondition := SiegelModularVarieties.SequenceOfBlowupsCondition.elimCondition_2
  coreInProof_13 := SiegelModularVarieties.SequenceOfBlowupsCondition.fractionRingMvPolynomial
  powBoundInProof_3 := SiegelModularVarieties.SequenceOfBlowupsCondition.fderivGt_2
  addLePow := SiegelModularVarieties.SequenceOfBlowupsCondition.existsBallAnalyticOnNhdMetric
  coreInProof_25 := SiegelModularVarieties.SequenceOfBlowupsCondition.matrixElim_3
  coreInProof_28 := SiegelModularVarieties.SequenceOfBlowupsCondition.memSubmodule
  coreInProof_31 := SiegelModularVarieties.SequenceOfBlowupsCondition.powBoundInProof_151
  coreInProof_4 := SiegelModularVarieties.SequenceOfBlowupsCondition.idealIdentityDet
  b0Impl := SiegelModularVarieties.SequenceOfBlowupsCondition.constantZeroInProof_2
  matrixCondition_18 := SiegelModularVarieties.SequenceOfBlowupsCondition.subringIdentitySingle
  coreInProof_52 := SiegelModularVarieties.SequenceOfBlowupsCondition.cardBoundMaps
  coreInProof_57 := SiegelModularVarieties.SequenceOfBlowupsCondition.hbasisSubmodule
  b1Impl := SiegelModularVarieties.SequenceOfBlowupsCondition.hchainDeriv
  b2Impl := SiegelModularVarieties.SequenceOfBlowupsCondition.hDrestrict_2
  coreInProof_19 := SiegelModularVarieties.SequenceOfBlowupsCondition.idealIdentitySym
  coreInProof_26 := SiegelModularVarieties.SequenceOfBlowupsCondition.elimProdSumType
  t1 := SiegelModularVarieties.SequenceOfBlowupsCondition.unfoldIdealIdentity
  t2 := SiegelModularVarieties.SequenceOfBlowupsCondition.ofRealAmMapMatrix
  t3Impl := SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_110
theorem cardIdentity : SiegelModularVarieties.SequenceOfBlowupsCondition.ModelInProof where
  coreInProof_60 := SiegelModularVarieties.SequenceOfBlowupsCondition.expSummable
  coreInProof_43 := SiegelModularVarieties.SequenceOfBlowupsCondition.symGtSymDistinct
  coreInProof_12 := SiegelModularVarieties.SequenceOfBlowupsCondition.inrSummable
  coreInProof_53 := SiegelModularVarieties.SequenceOfBlowupsCondition.continuousOnUnivContinuousOn
  coreInProof_59 := SiegelModularVarieties.SequenceOfBlowupsCondition.carrierMulMem
  coreInProof_61 := SiegelModularVarieties.SequenceOfBlowupsCondition.idealConditionGam
  coreInProof_42 := SiegelModularVarieties.SequenceOfBlowupsCondition.inrIntermediateField
  coreInProof_46 := SiegelModularVarieties.SequenceOfBlowupsCondition.overSpecHv
  coreInProof_62 := SiegelModularVarieties.SequenceOfBlowupsCondition.hrestInrSubmodule
  coreInProof_54 := SiegelModularVarieties.SequenceOfBlowupsCondition.spanUnivDen
  coreInProof_64 := SiegelModularVarieties.SequenceOfBlowupsCondition.hstabCard
  maxLeMaxRightMap := SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleSpanBound
  prodEqMul := SiegelModularVarieties.SequenceOfBlowupsCondition.locHcard
  full := SiegelModularVarieties.SequenceOfBlowupsCondition.lieAlgebraSymplectic
  coreInProof_38 := SiegelModularVarieties.SequenceOfBlowupsCondition.eqEmptyOrNonemptyLoc
  f1 := SiegelModularVarieties.SequenceOfBlowupsCondition.hcoordEach_4
  f2 := SiegelModularVarieties.SequenceOfBlowupsCondition.R.isDomainMvPolynomial
  f3Impl := SiegelModularVarieties.SequenceOfBlowupsCondition.hsurjHball
  f5 := SiegelModularVarieties.SequenceOfBlowupsCondition.evalSpanBound
  pairIdentity_2 := SiegelModularVarieties.SequenceOfBlowupsCondition.hcardCard_3

theorem submoduleFrame_11 : DomIntegralIdentityFinFaceData → submoduleFrame → ConjData → MvPolynomialSubringCondition_2 → OptimalSubvarieties.ValuationConditionDifferentiableOn := fun G l k b => (maxFactorial sMemEval cardIdentity G l k b).1.conjInProof_22
theorem submoduleFrame_12 : DomIntegralIdentityFinFaceData → submoduleFrame → ConjData → MvPolynomialSubringCondition_2 → OptimalSubvarieties.ValuationConditionDifferentiableOn → OptimalSubvarieties.MetricBallCondition_6 := fun G l k b _ => (maxFactorial sMemEval cardIdentity G l k b).1.conjInProof_26
theorem submoduleFrame_10 : DomIntegralIdentityFinFaceData → submoduleFrame → ConjData → MvPolynomialSubringCondition_2 → OptimalSubvarieties.ValuationConditionDifferentiableOn → OptimalSubvarieties.MetricBallCondition_6 → OptimalSubvarieties.ClosedConditionLieCondition := fun G l k b _ _ => (maxFactorial sMemEval cardIdentity G l k b).1.conjInProof_36
theorem submoduleFrame_9 : DomIntegralIdentityFinFaceData → submoduleFrame → ConjData → MvPolynomialSubringCondition_2 → OptimalSubvarieties.ValuationConditionDifferentiableOn → OptimalSubvarieties.MetricBallCondition_6 → OptimalSubvarieties.ClosedConditionLieCondition → OptimalSubvarieties.ClsCondition_2 :=
  fun G l k b _ _ _ => (maxFactorial sMemEval cardIdentity G l k b).1.clsCondition
theorem submoduleFrame_30 : DomIntegralIdentityFinFaceData → submoduleFrame → ConjData → MvPolynomialSubringCondition_2 → MvPolynomialSymCondition := fun G l k b => (maxFactorial sMemEval cardIdentity G l k b).2.1
theorem submoduleFrame_33 : DomIntegralIdentityFinFaceData → submoduleFrame → ConjData → MvPolynomialSubringCondition_2 → SubmoduleSubmoduleLieCondition := fun G l k b => (maxFactorial sMemEval cardIdentity G l k b).2.2.1
theorem submoduleFrameSubalgebra_3 : DomIntegralIdentityFinFaceData → submoduleFrame → ConjData → MvPolynomialSubringCondition_2 → subalgebraInProof_13 ∧ MvPolynomialSymCondition ∧ SubmoduleSubmoduleLieCondition ∧ BinaryPolynomialIsAlgClosedCondition := maxFactorial sMemEval cardIdentity

end OptimalSubvarieties.UniformizingMaps
