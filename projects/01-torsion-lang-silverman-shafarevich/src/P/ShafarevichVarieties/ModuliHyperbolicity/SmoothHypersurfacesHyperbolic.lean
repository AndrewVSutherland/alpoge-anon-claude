import P.ShafarevichVarieties.ModuliHyperbolicity.EuclideanSpaceLiouville
import P.ShafarevichVarieties.ModuliHyperbolicity.AdjoinRange
import P.ShafarevichVarieties.ModuliHyperbolicity.HasSumInnerPGen
import P.ShafarevichVarieties.ModuliHyperbolicity.TransitionMap
import P.ShafarevichVarieties.ModuliHyperbolicity.ExtInnerLeftEnd
import P.ShafarevichVarieties.ModuliHyperbolicity.InnerCut
import P.ShafarevichVarieties.ModuliHyperbolicity.TendstoIffNormSubTendstoZeroConv
import P.ShafarevichVarieties.ModuliHyperbolicity.Shift
import P.ShafarevichVarieties.ModuliHyperbolicity.ToEuclideanCLMConjTransposeZero
import P.ShafarevichVarieties.ModuliHyperbolicity.ElimSubmoduleAevalIffMap
import P.ShafarevichVarieties.ModuliHyperbolicity.NormInnerLeNormNormSubLeOfLe
import P.ShafarevichVarieties.ModuliHyperbolicity.IsSymmetricInnerZeroLeft
import P.ShafarevichVarieties.ModuliHyperbolicity.RootIff
import P.ShafarevichVarieties.ModuliHyperbolicity.CompleteOfFiniteDimensionalLinearMapOfTendsto
import P.ShafarevichVarieties.ModuliHyperbolicity.TermInnerSelfEqNormSq
import P.ShafarevichVarieties.ModuliHyperbolicity.CenterInvariant
import P.ShafarevichVarieties.ModuliHyperbolicity.ContDiffOnInfty
import P.ShafarevichVarieties.ModuliHyperbolicity.FlipM
import P.ShafarevichVarieties.ModuliHyperbolicity.SumXMulPderivPowEqZeroIff
import P.ShafarevichVarieties.ModuliHyperbolicity.Bound2
import P.ShafarevichVarieties.ModuliHyperbolicity.ProjectiveVarieties
import P.ShafarevichVarieties.ModuliHyperbolicity.SmulEqCMulPderiv
import P.ShafarevichVarieties.ModuliHyperbolicity.IsOpenMap
import P.ShafarevichVarieties.ModuliHyperbolicity.Bound
import P.ShafarevichVarieties.ModuliHyperbolicity.CommSubRight
import P.ShafarevichVarieties.ModuliHyperbolicity.StatementEqProofType
import P.ShafarevichVarieties.ModuliHyperbolicity.Add
import P.ShafarevichVarieties.ModuliHyperbolicity.CommuteAddLeft
import P.ShafarevichVarieties.ModuliHyperbolicity.SingleCondition
import P.ShafarevichVarieties.ModuliHyperbolicity.Split
import P.ShafarevichVarieties.ModuliHyperbolicity.GenSubmoduleMap
import P.ShafarevichVarieties.ModuliHyperbolicity.HasCompactSupportFiniteDimensional
import P.ShafarevichVarieties.ModuliHyperbolicity.EnormAbsLeOfSqLeSq
import P.ShafarevichVarieties.ModuliHyperbolicity.Fin
import P.ShafarevichVarieties.ModuliHyperbolicity.ValuationLePow
import P.ShafarevichVarieties.ModuliHyperbolicity.ArithmeticAction
import P.ShafarevichVarieties.ModuliHyperbolicity.Closed
import P.ShafarevichVarieties.ModuliHyperbolicity.ProveClosedDistanceConstraints
import P.ShafarevichVarieties.ModuliHyperbolicity.OrthonormalOrthonormalIffIte
import P.ShafarevichVarieties.ModuliHyperbolicity.CoeffGt
import P.ShafarevichVarieties.ModuliHyperbolicity.ScalarColumnImage
import P.ShafarevichVarieties.ModuliHyperbolicity.ValueNonnegFieldIdentity
import P.ShafarevichVarieties.ModuliHyperbolicity.SmoothHypersurfaces
import P.ShafarevichVarieties.ModuliHyperbolicity.SmoothHypersurfaces3
import P.ShafarevichVarieties.ModuliHyperbolicity.InlIdentityMap
import P.ShafarevichVarieties.ModuliHyperbolicity.SmoothHypersurfaces2
import P.ShafarevichVarieties.ModuliHyperbolicity.Low
import P.ShafarevichVarieties.ModuliHyperbolicity.MatrixIdentityPiLpMap
import P.ShafarevichVarieties.ModuliHyperbolicity.InjMapEqZeroIffMap
import P.ShafarevichVarieties.ModuliHyperbolicity.AndMono
import P.ShafarevichVarieties.ModuliHyperbolicity.InjectiveIdentityMemBallIffNormMap
import P.ShafarevichVarieties.ModuliHyperbolicity.AnalyticAtConstLogLtLog
import P.ShafarevichVarieties.ModuliHyperbolicity.DecreasingByArrGtMap
import P.ShafarevichVarieties.ModuliHyperbolicity.Liouville
import P.ShafarevichVarieties.ModuliHyperbolicity.Gen
import P.ShafarevichVarieties.ModuliHyperbolicity.CenterInvariant2
import P.ShafarevichVarieties.ModuliHyperbolicity.Submodule
import P.ShafarevichVarieties.ModuliHyperbolicity.NormEqSqrtReInnerSize
import P.ShafarevichVarieties.ModuliHyperbolicity.Hyperbolic

namespace SmoothHypersurfaces

theorem Hodge.mvPolynomialIffEval : Hodge.TruncCarrier where
  subfieldInProof_4 := Hodge.adjoinRange_11
  hcoordEach := Hodge.hcoordEachSubmodule
  NumberFieldLamCondition := Hodge.injInjective_8
  hscalarImpl := Hodge.smoothHypersurfaces_44
  FrameCondition_2 := Hodge.smoothHypersurfaces_30
  CardMvPolynomialCondition_2 := Hodge.innerSelfEqNormSqToKOfRealPow
  ClosedConditionSubmoduleCondition := Hodge.dualNumber_3
  euclideanSpace := Hodge.smoothHypersurfaces_38
  hMap_11 := Hodge.elimSubmoduleAevalIffMap
  submonoidInProof := Hodge.smoothHypersurfaces_27
  G2 := Hodge.smoothHypersurfaces_21
  colIdentityMemValuationSubring := Hodge.rootIff
  BinaryPolynomialImpl := Hodge.starIdentityFinMap
  subIff := Hodge.smallConstantZeroMap
  ModelSpecCondition := Hodge.hwHs
  A0Impl := Hodge.contDiffOnInfty
  A1 := Hodge.submoduleMatrixAllMap
  A2 := Hodge.nilInProof_2
  BallEncardCondition := Hodge.polynomialAevalMap
  BallSigCondition := Hodge.projectiveVarieties_10
  BallDifferentiableOnCondition := Hodge.subGtBoundMap
  CardBallCondition := Hodge.isOpenMapInProof
  LieVanishingIdealCondition := Hodge.replaceIsHomogeneousZeroMap
  K1 := Hodge.addBoundEtaleCoordinatesMap
  K2 := Hodge.allPderivGtMap_2
  subgroupInProof_7 := Hodge.allPderivGtMap
  IntermediateFieldSubgroupEquiv := Hodge.eMembershipSubLeftMap
  E1Impl := Hodge.singleCondition
  E2 := Hodge.fderivToLinearMapMap
  E3 := Hodge.genSubmoduleMap
  SubPairwiseCondition := Hodge.hasCompactSupportFiniteDimensional
  FullCondition := Hodge.domAddSubmonoidMap
  E6 := Hodge.keyContinuousMap
  E7 := Hodge.haveICompleteSpaceMap
  submoduleMatrix := Hodge.endInrMap
  N2 := Hodge.closedInProof_19
  T1 := Hodge.closedInProof_7
  T2Impl := Hodge.framesInProof_5
  SpanBoundArithmeticActionCondition := Hodge.uniformFrames
  M0 := Hodge.matrixEuclideanSpace
  M1Impl := Hodge.valueNonnegFieldIdentity
  M2 := Hodge.smoothHypersurfaces_18
  M3Impl := Hodge.smoothHypersurfaces_32
  NumberFieldValuationCondition := Hodge.inlIdentityMap
  NumberFieldValuationCondition_2 := Hodge.smoothHypersurfaces_19
  NumberFieldLogHeightCondition_2 := Hodge.matrixIdentityMatrixMap
  MatrixSpanBoundCondition := Hodge.matrixIdentityPiLpMap
  MvPolynomialCondition_2 := Hodge.injMapEqZeroIffMap
  S0 := Hodge.andMono
  S1 := Hodge.injectiveIdentityMemBallIffNormMap
  S2Impl := Hodge.liouvilleInProof_84
  NumberFieldIndepConditionCondition := Hodge.decreasingByArrGtMap
  mvPolynomialInProof_18 := Hodge.liouvilleInProof_85
  NumberFieldFinrankCondition_7 := Hodge.keyGenMap
  CharZeroSubmoduleCondition := Hodge.piNormLtIffMap
  SubmoduleCondition_9 := Hodge.liftInProof_17
  LieToRCondition := Hodge.liftInProof_16
  hyperbolicInProof_2 := Hodge.hyperbolicInProof

theorem mvPolynomialIsHomogeneous_2 : ProjectiveVarietiesCondition_4 := Hodge.mvPolynomialIffEval.mvPolynomialIsHomogeneous_2

theorem hyperbolic : HyperbolicImpl := Hodge.mvPolynomialIffEval.smoothHypersurfacesHyperbolic

end SmoothHypersurfaces
