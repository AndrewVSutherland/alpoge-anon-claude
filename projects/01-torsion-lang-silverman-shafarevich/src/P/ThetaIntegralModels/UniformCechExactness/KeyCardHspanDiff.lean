module
public import P.ThetaIntegralModels.UniformCechExactness.IsEmptyOrNonemptyHempty
public import P.ThetaIntegralModels.UniformCechExactness.SmulSumSmulSmul
public import P.ThetaIntegralModels.UniformCechExactness.UnfoldExistsNeZeroOfSumNeZero
public import P.ThetaIntegralModels.UniformCechExactness.CardEqRank
public import P.ThetaIntegralModels.UniformCechExactness.MatrixMulVecSum
public import P.ThetaIntegralModels.UniformCechExactness.VertexAddMonoidAlgebra
public import P.ThetaIntegralModels.UniformCechExactness.NeIffFinsupp
public import P.ThetaIntegralModels.UniformCechExactness.HconeArbitrary
public import P.ThetaIntegralModels.UniformCechExactness.AddMonoidAlgebraGradeBy
public import P.ThetaIntegralModels.UniformCechExactness.HliveUniv
public import P.ThetaIntegralModels.UniformCechExactness.HliftCard
public import P.ThetaIntegralModels.UniformCechExactness.HliftNotImpComm
public import P.ThetaIntegralModels.UniformCechExactness.HdiffHcomm
public import P.ThetaIntegralModels.UniformCechExactness.TwistToNat
public import P.ThetaIntegralModels.UniformCechExactness.RankTwist
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeights
public import P.ThetaIntegralModels.UniformCechExactness.FlatLinearMap
public import P.ThetaIntegralModels.UniformCechExactness.HstepHexact
public import P.ThetaIntegralModels.UniformCechExactness.DiffMulVecLin
public import P.ThetaIntegralModels.UniformCechExactness.IdealQuotient
public import P.ThetaIntegralModels.UniformCechExactness.HbaseBaseChange
public import P.ThetaIntegralModels.UniformCechExactness.IteratedPreimageFinitePresentation
public import P.ThetaIntegralModels.UniformCechExactness.IsNoetherianNoetherian
public import P.ThetaIntegralModels.UniformCechExactness.Hstep
public import P.ThetaIntegralModels.UniformCechExactness.HzeroHflat
public import P.ThetaIntegralModels.UniformCechExactness.HflatFlat
public import P.ThetaIntegralModels.UniformCechExactness.HflatHcharts
public import P.ThetaIntegralModels.UniformCechExactness.HspanDiff
public import P.ThetaIntegralModels.UniformCechExactness.MvPolynomialDiff
public import P.ThetaIntegralModels.UniformCechExactness.HrankHtwist
public import P.ThetaIntegralModels.UniformCechExactness.HNInjectiveIdealIdentity
public import P.ThetaIntegralModels.UniformCechExactness.SubmoduleZeroMem

@[expose] public section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

theorem hconeArbitrary_2 : LinearOrderCardCondition_4.{u} :=
  hconeArbitrary vertexAddMonoidAlgebra neIffFinsupp

theorem hdiffHcommHliftCard : LinearOrderCardCondition.{u} :=
  hdiffHcomm smulSumSmulSmul unfoldExistsNeZeroOfSumNeZero
    cardEqRank matrixMulVecSum
    (hliftCard addMonoidAlgebraGradeBy)
    (hliftNotImpComm hliveUniv addMonoidAlgebraGradeBy) hconeArbitrary_2

theorem keyCard_3 : LinearOrderCardCondition_5.{u} :=
  keyCard_2 hdiffHcommHliftCard hconeArbitrary_2 unfoldExistsNeZeroOfSumNeZero

theorem subLeKeyCard : LinearOrderCardCondition_2.{u} := subLe_3 keyCard_3

theorem keyCard_4 : LinearOrderCardCondition_3.{u} := baseChangeSubLe keyCard_3

theorem hstepHexactRankTwist : FlatSubmoduleIdentityCondition.{u} :=
  hstepHexact twistToNat rankTwist_2 arithmeticAbelianHeights_214
    flatLinearMap

theorem rankTwist_3 : FlatBaseChangeCondition.{u} :=
  diffMulVecLin rankTwist_2 arithmeticAbelianHeights_214

theorem idealQuotient_18 : NonZeroDivisorsSubmoduleIdentity.{u} := idealQuotient_10

theorem rankTwist_4 : BaseChangeAlgebraMapCondition_2.{u} :=
  hbaseBaseChange rankTwist_2 arithmeticAbelianHeights_214

theorem arithmeticAbelianHeights_283 : IsNoetherianRingFlatCondition.{u} := iteratedPreimageFinitePresentation twistToNat

theorem hstepInProof_3 : IsNoetherianRingMatrixCondition_2.{u} :=
  hstepInProof_2 isNoetherianNoetherian_4

theorem hflatHchartHflatFlat : LinearOrderIdealCondition_6.{u} :=
  hflatHchart subLeKeyCard hflatFlat
    (hflatHcharts hzeroHflat)

theorem keyCardHspanDiff : IsNoetherianRingLinearOrderCondition :=
  isEmptyOrNonemptyHempty keyCard_4 hflatHchartHflatFlat
    (hspanDiff hstepInProof_3) hstepHexactRankTwist mvPolynomialDiff
    hrankHtwist hNInjectiveIdealIdentity submoduleZeroMem

end Arithmetic.AbelianHeights.UniformCechExactness
