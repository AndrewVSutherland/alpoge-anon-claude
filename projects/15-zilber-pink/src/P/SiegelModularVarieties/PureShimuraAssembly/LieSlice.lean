import P.SiegelModularVarieties.ThetaCharacteristicMaps.BijOn
import P.SiegelModularVarieties.PureShimuraAssembly.SubgroupSubDep
import P.SiegelModularVarieties.PureShimuraAssembly.HpMkQ
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.MetricBall
import P.SiegelModularVarieties.PureShimuraAssembly.HballMetric
import P.SiegelModularVarieties.PureShimuraAssembly.IntermediateFieldAdjoin
import P.SiegelModularVarieties.PureShimuraAssembly.ElimHGdefMap
import P.SiegelModularVarieties.PureShimuraAssembly.EmbBall
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal
import P.SiegelModularVarieties.NoetherianClosedSets.IsNoetherianNoetherianMap
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrix
import P.SiegelModularVarieties.NoetherianClosedSets.OfFun
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrix2
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrix5
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrix4
import P.SiegelModularVarieties.NoetherianClosedSets.IsInvertible
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrixBinaryPolynomial
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrix3
import P.SiegelModularVarieties.NoetherianClosedSets.FiniteTypeOut
import P.SiegelModularVarieties.UniformizingMaps.MemSubringIdentity
import P.SiegelModularVarieties.PureShimuraAssembly.Shift
import P.PureShimuraVarieties.GaloisActionOnPoints.CardLinearIndependentCondition
import P.SiegelModularVarieties.PureShimuraAssembly.PowEqRange
import P.SiegelModularVarieties.PureShimuraAssembly.SpanBoundLeK
import P.SiegelModularVarieties.PureShimuraAssembly.AddBoundSubring
import P.SiegelModularVarieties.PureShimuraAssembly.UniformPoints
import P.SiegelModularVarieties.PureShimuraAssembly.RowIdentity
import P.PureShimuraVarieties.ShimuraDatumOperations.HconnMulKroneckerMul
import P.PureShimuraVarieties.LieLattices.IMulIHconn
import P.PureShimuraVarieties.DerivativeEstimates.LamNeZero
import P.SiegelModularVarieties.BoundedRealizations.FillMetric
import P.SiegelModularVarieties.PureShimuraAssembly.VanishingIdealIff
import P.PureShimuraVarieties.ShimuraDatumOperations.ApplyMulVecLinApply
import P.PureShimuraBounds.AlgebraicPointConditions.Restrict
import P.PureShimuraVarieties.LieLattices.CenterInvariant
import P.IntegralShimuraModels.MaximalSpecialFiniteness.FderivIdentity
import P.IntegralShimuraModels.MaximalSpecialFiniteness.DerivationMvPolynomial
import P.SiegelModularVarieties.UniformizingMaps.IdealIdentity
import P.SiegelModularVarieties.UniformizingMaps.BijSuperset
import P.IntegralShimuraModels.MaximalSpecialFiniteness.ExpIdentity
import P.PureShimuraVarieties.GeneralPosition.PrimrecPrimrecRelCondition
import P.PureShimuraVarieties.GeneralPosition.FullEvalRename
import P.PureShimuraVarieties.ShimuraDatumOperations.FreeAlgebraLePow
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleSubmoduleIdentity
import P.PureShimuraVarieties.LieLattices.KeepCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.AdelicGaloisAction.ValuationPrimesSubmoduleSubmodule
import P.SiegelModularVarieties.PureShimuraAssembly.SubAddCancelAddMem
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SubLeftMulVecNeg
import P.SiegelModularVarieties.PureShimuraAssembly.Count
import P.SiegelModularVarieties.PureShimuraAssembly.HsRange
import P.PureShimuraVarieties.HermitianSymmetricDomains.Subring
import P.SiegelModularVarieties.PureShimuraAssembly.SmulRightAddRight
import P.PureShimuraVarieties.HermitianSymmetricDomains.PolynomialIdentityEqIdeal

set_option autoImplicit false
namespace PureShimuraInputs

structure AllData : Prop where

theorem submoduleMatrix_29 (_o : AllData) : SiegelModularVarieties.F.submoduleMatrix :=
  SiegelModularVarieties.F.submoduleMatrix_43
theorem submoduleMatrix_40 (o : AllData) : SiegelModularVarieties.F.SubgroupClosedCondition :=
  SiegelModularVarieties.F.submoduleMatrix_54 (submoduleMatrix_29 o)
theorem submoduleMatrix_44 (_o : AllData) : SiegelModularVarieties.F.IsDomainFiniteTypeCondition :=
  SiegelModularVarieties.F.finiteTypeOut
theorem submoduleMatrix_34 (o : AllData) : SiegelModularVarieties.F.submoduleMatrix_9 :=
  SiegelModularVarieties.F.submoduleMatrix_31 (submoduleMatrix_44 o)
theorem submoduleMatrixHselfUnfold_2 (_o : AllData) : SiegelModularVarieties.F.ModelClosedConditionCondition_2 :=
  SiegelModularVarieties.F.ofFunInProof
theorem submoduleMatrixHselfUnfold (o : AllData) : SiegelModularVarieties.F.ModelClosedConditionCondition :=
  SiegelModularVarieties.F.submoduleMatrix_49 (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o)
theorem submoduleMatrixCoefficientNorm (_o : AllData) : SiegelModularVarieties.F.colIdentityMemValuationSubring :=
  SiegelModularVarieties.F.isInvertible
theorem allDataHcomapRange (_o : AllData) : SiegelModularVarieties.F.SubfieldCountableCondition :=
  SiegelModularVarieties.F.cardinalInProof
theorem binaryPolynomialSubmoduleMatrix (o : AllData) : SiegelModularVarieties.F.IdealMvPolynomialCondition_11 :=
  SiegelModularVarieties.F.isNoetherianNoetherianMap (allDataHcomapRange o)
theorem binaryPolynomial_2 (o : AllData) : SiegelModularVarieties.F.BinaryPolynomialImpl :=
  SiegelModularVarieties.F.submoduleMatrixBinaryPolynomial_3 (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (submoduleMatrixCoefficientNorm o) (binaryPolynomialSubmoduleMatrix o)
theorem lieInProof_11 (_o : AllData) : PureShimura.Lie.PtsBijOnCondition :=
  PureShimura.L.lieInProof_3
theorem canonicalHeights_7 (_o : AllData) : PureShimura.F.CanonicalHeightsImpl :=
  PureShimura.L.canonicalHeights
theorem lieInProof_10 (_o : AllData) : PureShimura.Lie.TailGtPolynomialCondition :=
  PureShimura.L.lieInProof_6
theorem lieTheor (_o : AllData) : PureShimura.N.EqvSymCondition :=
  PureShimura.L.continuousContinuous
theorem lieLieTheor_2 (o : AllData) : PureShimura.F.LieSubmoduleSubmoduleCondition :=
  PureShimura.L.antisymmPowBound (lieInProof_11 o) (lieInProof_10 o) (lieTheor o)
theorem lieHcMin (_o : AllData) : PureShimura.F.SymplecticGroupSubDepCondition :=
  PureShimura.L.injMatrix
theorem mvPolynomialInProof_281 (_o : AllData) : PureShimura.mvPolynomialInProof_2.LieContinuousOnCondition :=
  PureShimura.mvPolynomialInProof_2.existsIdealSpan
theorem mvPolynomialInProof_58 (o : AllData) : PureShimura.mvPolynomialInProof_2.SubringAddSubgroupCondition :=
  mvPolynomialInProof_281 o (lieInProof_11 o) (lieInProof_10 o)
theorem mvPolynomialInProof_277 (_o : AllData) : PureShimura.mvPolynomialInProof_2.ThmCondition :=
  PureShimura.mvPolynomialInProof_2.subringInProof_26
theorem mvPolynomialInProof_66 (o : AllData) : PureShimura.mvPolynomialInProof_2.BasisDifferentiableCondition :=
  mvPolynomialInProof_277 o (lieInProof_11 o) (lieInProof_10 o) (mvPolynomialInProof_58 o)
theorem mvPolynomialInProof_259 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsBaseCondition_2 :=
  PureShimura.mvPolynomialInProof_2.comapDistinct
theorem mvPolynomialInProof_79 (o : AllData) : PureShimura.mvPolynomialInProof_2.OneCardCondition :=
  mvPolynomialInProof_259 o (canonicalHeights_7 o)
theorem mvPolynomialInProof_279 (_o : AllData) : PureShimura.mvPolynomialInProof_2.BaseConditionMinpolyIdentity_2 :=
  PureShimura.mvPolynomialInProof_2.differentiableMulVecLin
theorem mvPolynomialInProof_48 (o : AllData) : PureShimura.mvPolynomialInProof_2.CastGtContinuousOnCondition :=
  mvPolynomialInProof_279 o (mvPolynomialInProof_58 o) (mvPolynomialInProof_66 o)
theorem mvPolynomialInProof_288 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsSubMembership_2 :=
  PureShimura.mvPolynomialInProof_2.iffClosedForms
theorem mvPolynomialInProof_286 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsSubringCondition_2 :=
  PureShimura.mvPolynomialInProof_2.ackBound
theorem lieLieTheor_3 (_o : AllData) : PureShimura.N.SubfieldCountableCondition :=
  PureShimura.L.comapIdentityConnectedComponentIn
theorem lieInProof_14 (_o : AllData) : PureShimura.Lie.MatrixIsHomogeneousCondition :=
  PureShimura.L.lieInProof_9
theorem lieInProof_19 (_o : AllData) : PureShimura.Lie.PtsTailGtCondition :=
  PureShimura.L.lieInProof_13
theorem subringInProof_46 (o : AllData) : PureShimura.AutomorphicForms.BasisAevalIdentityCondition :=
  PureShimura.AutomorphicForms.P.coneEqZero_2 (lieTheor o) (lieLieTheor_3 o) (lieInProof_11 o) (lieInProof_10 o) (lieInProof_14 o) (lieInProof_19 o)
theorem mvPolynomialInProof_75 (o : AllData) : PureShimura.mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2 :=
  mvPolynomialInProof_286 o (canonicalHeights_7 o) (subringInProof_46 o) (mvPolynomialInProof_58 o)
theorem mvPolynomialInProof_68 (o : AllData) : PureShimura.mvPolynomialInProof_2.SubMembershipClosedCondition :=
  mvPolynomialInProof_288 o (canonicalHeights_7 o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_75 o)
theorem mvPolynomialInProof_265 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsCondition_4 :=
  PureShimura.mvPolynomialInProof_2.vEqZero
theorem mvPolynomialInProof_69 (o : AllData) : PureShimura.mvPolynomialInProof_2.MatrixIsHomogeneousCondition :=
  mvPolynomialInProof_265 o (canonicalHeights_7 o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_48 o)
theorem mvPolynomialInProof_261 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsSubgroupCondition :=
  PureShimura.mvPolynomialInProof_2.mvPolynomialEqAeval_2
theorem lieLieTheor (o : AllData) : PureShimura.F.LieSubmoduleCondition :=
  PureShimura.L.connectedComponentInSubsetReplace (lieInProof_11 o) (lieInProof_10 o) (lieTheor o) (lieLieTheor_3 o)
theorem mvPolynomialInProof_268 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsBaseCondition :=
  PureShimura.mvPolynomialInProof_2.isIntegralToSubring
theorem schemeSettingSubmoduleMatrix (_o : AllData) : SiegelModularVarieties.SubmoduleMatrixSpanBoundCondition :=
  SiegelModularVarieties.SchemeSettingImpl.subgroupSubDep
theorem submoduleMatrixIdealCondition_4 (_o : AllData) : SiegelModularVarieties.IsOpenDifferentiableOnCondition_3 :=
  SiegelModularVarieties.withTopZeroAdd
theorem submoduleMatrixIdealCondition (o : AllData) : SiegelModularVarieties.IdealMvPolynomialCondition_4 :=
  schemeSettingSubmoduleMatrix o (submoduleMatrixIdealCondition_4 o)
theorem hcMinCanonicalHeights (_o : AllData) : SiegelModularVarieties.S2Impl :=
  SiegelModularVarieties.hcMin_2
theorem hcMinCoefficientNorm (_o : AllData) : SiegelModularVarieties.NumberFieldFinrankCondition_7 :=
  SiegelModularVarieties.hcMin
theorem findLie (o : AllData) : PureShimura.LieDerivationCondition :=
  PureShimura.R.mulBoundCardGt (hcMinCoefficientNorm o)
theorem findFindLie (o : AllData) : PureShimura.F.RelBoundSubmoduleSubmoduleCondition_2 :=
  PureShimura.TorCondition.find (findLie o)
theorem canonicalHeightsMvPolynomial_2 (o : AllData) : PureShimura.F.RelBoundSubmoduleSubmoduleCondition :=
  PureShimura.TorCondition.addBoundSubmoduleBound (hcMinCanonicalHeights o) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin o) (findFindLie o)
theorem canonicalHeightsMvPolynomial (o : AllData) : PureShimura.F.IsCompactRelBoundCondition :=
  PureShimura.TorCondition.isCompactRelBound (canonicalHeights_7 o) (lieLieTheor_2 o) (lieHcMin o) (mvPolynomialInProof_66 o) (canonicalHeightsMvPolynomial_2 o)
theorem mvPolynomialLieCondition (_o : AllData) : PureShimura.mvPolynomialInProof_2.LieCondition_3 :=
  PureShimura.mvPolynomialInProof_2.lieCondition_2
theorem mvPolynomialInProof_231 (o : AllData) : PureShimura.mvPolynomialInProof_2.BaseConditionMinpolyIdentity :=
  mvPolynomialLieCondition o (lieInProof_11 o) (lieInProof_10 o) (lieLieTheor o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_66 o)
theorem mvPolynomialInProof_272 (_o : AllData) : PureShimura.mvPolynomialInProof_2.MeasureNNRealCondition :=
  PureShimura.mvPolynomialInProof_2.detLog
theorem mvPolynomialInProof_195 (o : AllData) : PureShimura.mvPolynomialInProof_2.IsCompactSpanBoundCondition :=
  mvPolynomialInProof_272 o (mvPolynomialInProof_66 o)
theorem mvPolynomialInProof_248 (_o : AllData) : PureShimura.mvPolynomialInProof_2.SubmoduleMatrixBaseCondition :=
  PureShimura.mvPolynomialInProof_2.bMemV
theorem submoduleMatrix_59 (_o : AllData) : SiegelModularVarieties.DifferentiableOnMetricCondition :=
  SiegelModularVarieties.hballMetric
theorem subringInProof_125 (_o : AllData) : PureShimura.AutomorphicForms.SubmoduleCanonicalHeightsCondition :=
  PureShimura.AutomorphicForms.Y.addBoundVarAtlas
theorem subringLie_2 (_o : AllData) : OptimalSubvarieties.UniformizingMaps.IsOpenDifferentiableOnCondition_2 :=
  OptimalSubvarieties.UniformizingMaps.Q.differentiableAtGtFderiv
theorem subringLie (o : AllData) : PureShimura.MonodromyFramework.BasisDifferentiableCondition :=
  PureShimura.MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.subringInProof_26 (lieInProof_11 o) (lieInProof_10 o) (subringLie_2 o)
theorem subringInProof_52 (o : AllData) : PureShimura.AutomorphicForms.SubalgebraCastGtCondition :=
  PureShimura.AutomorphicForms.P.addBoundIdeal (subringInProof_46 o) (subringLie o) (canonicalHeights_7 o)
theorem subringSubmodule (o : AllData) : PureShimura.AutomorphicForms.submoduleInProof_10 :=
  PureShimura.AutomorphicForms.P.submoduleInProof_199 (subringInProof_46 o) (lieTheor o) (lieLieTheor_3 o) (lieInProof_11 o) (subringLie o) (canonicalHeights_7 o)
theorem subringInProof_133 (_o : AllData) : PureShimura.AutomorphicForms.CanonicalHeightsSubmoduleCondition :=
  PureShimura.AutomorphicForms.Y.redSubring
theorem schemeSettingHcHbase (_o : AllData) : SiegelModularVarieties.SubmoduleIsHomogeneousCondition :=
  SiegelModularVarieties.SchemeSettingImpl.minLeLeft
theorem schemeSettingCoefficientNorm (_o : AllData) : SiegelModularVarieties.TendstoFilterCondition :=
  SiegelModularVarieties.zmultiplesInProof
theorem mvPolynomialHcMin (_o : AllData) : SiegelModularVarieties.NumberFieldIndepConditionCondition :=
  SiegelModularVarieties.kroneckerMapInProof
theorem lieTheorSubring (o : AllData) : PureShimura.SubmoduleIsHomogeneousCondition :=
  PureShimura.R.polynomialIdentityEqIdeal (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o) (mvPolynomialHcMin o) (hcMinCoefficientNorm o)
theorem lieTheorSubring_3 (_o : AllData) : PureShimura.N.IsProbabilityMeasureCondition :=
  PureShimura.N.MatchScalarsInterMemTheory.fixedFieldMemIcc
theorem lieTheorSubring_2 (o : AllData) : PureShimura.N.NumberFieldSubmoduleCondition :=
  lieTheorSubring_3 o (lieTheor o) (lieLieTheor_3 o)
theorem subringInProof_107 (o : AllData) : PureShimura.AutomorphicForms.MinpolyIdentitySliceCondition :=
  PureShimura.N.AndSelfIffIsComplOrthogonalIffTheory.subringInProof_84 (lieTheor o) (lieLieTheor_3 o) (lieTheorSubring_2 o) (lieLieTheor o)
theorem subringInProof_138 (o : AllData) : PureShimura.AutomorphicForms.CastGtCardCondition :=
  PureShimura.AutomorphicForms.P.addBoundNonnegOfMulNonnegLeft (subringInProof_46 o) (subringLie o)
theorem subringInProof_87 (o : AllData) : PureShimura.AutomorphicForms.IsCompactIsOpenCondition :=
  PureShimura.AutomorphicForms.Y.matrixInProof_30 (lieTheor o) (lieLieTheor_3 o) (lieTheorSubring_2 o) (subringInProof_46 o)
theorem subringInProof_128 (_o : AllData) : PureShimura.AutomorphicForms.UltrafilterFilterCondition_2 :=
  PureShimura.N.endInProof.subringInProof_99
theorem subringInProof_136 (o : AllData) : PureShimura.AutomorphicForms.SubringExtCastGtCondition :=
  PureShimura.AutomorphicForms.G.powEqRange (lieInProof_11 o) (lieInProof_10 o) (lieLieTheor_3 o) (subringInProof_46 o)
theorem subringInProof_88 (o : AllData) : PureShimura.AutomorphicForms.SubmoduleSubmoduleSubringCondition :=
  PureShimura.AutomorphicForms.B.mvPolynomialCondInr (lieInProof_11 o) (lieTheor o) (lieLieTheor_3 o) (canonicalHeights_7 o) (subringInProof_46 o) (subringInProof_52 o) (subringInProof_138 o) (subringInProof_87 o) (subringInProof_128 o) (subringInProof_107 o) (subringInProof_136 o)
theorem subringInProof_123 (o : AllData) : PureShimura.AutomorphicForms.SubmoduleSubmoduleMinpolyIdentity :=
  subringInProof_133 o (lieTheorSubring o) (lieTheor o) (lieLieTheor_3 o) (lieTheorSubring_2 o) (subringInProof_107 o) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin o) (canonicalHeightsMvPolynomial_2 o) (subringInProof_46 o) (subringInProof_52 o) (subringInProof_88 o) (subringInProof_87 o)
theorem metricBallSubring (_o : AllData) : SiegelModularVarieties.CardBallCondition :=
  SiegelModularVarieties.metricBall_2
theorem subringInProof_115 (o : AllData) : PureShimura.AutomorphicForms.FinrankSubmoduleCondition_2 :=
  PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.finOfFinite (metricBallSubring o)
theorem subringSubringSubmodule (o : AllData) : PureShimura.F.SubringLinearIndependentCondition :=
  subringInProof_125 o (lieLieTheor o) (subringInProof_52 o) (subringSubmodule o) (subringInProof_123 o) (subringInProof_115 o)
theorem submoduleMatrixCanonicalHeights_2 (o : AllData) : PureShimura.F.MinpolyIdentityMvPolynomialCondition :=
  PureShimura.TorCondition.primeFull (subringSubringSubmodule o)
theorem submoduleMatrixCanonicalHeights (o : AllData) : PureShimura.CharZeroFamCondition :=
  PureShimura.TorCondition.vanishingIdealIff (submoduleMatrixIdealCondition o) (submoduleMatrix_59 o) (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin o) (canonicalHeightsMvPolynomial o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_231 o) (mvPolynomialInProof_195 o) (submoduleMatrixCanonicalHeights_2 o)
theorem mvPolynomialInProof_164 (o : AllData) : PureShimura.mvPolynomialInProof_2.BaseConditionDistBoundCondition :=
  mvPolynomialInProof_248 o (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (lieLieTheor o) (submoduleMatrixCanonicalHeights o)
theorem mvPolynomialInProof_289 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsPolynomialCondition :=
  PureShimura.mvPolynomialInProof_2.int
theorem mvPolynomialInProof_190 (o : AllData) : PureShimura.mvPolynomialInProof_2.MvPolynomialTopCondition :=
  mvPolynomialInProof_289 o (canonicalHeights_7 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_75 o)
theorem mvPolynomialInProof_278 (_o : AllData) : PureShimura.mvPolynomialInProof_2.PolynomialMvPolynomialCondition_12 :=
  PureShimura.mvPolynomialInProof_2.inlAeval
theorem mvPolynomialInProof_233 (o : AllData) : PureShimura.mvPolynomialInProof_2.UniformBoundsGeneralPosition :=
  mvPolynomialInProof_268 o (submoduleMatrixIdealCondition o) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (canonicalHeightsMvPolynomial o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_75 o) (mvPolynomialInProof_231 o) (mvPolynomialInProof_195 o) (mvPolynomialInProof_164 o) (mvPolynomialInProof_190 o) (mvPolynomialInProof_278 o)
theorem mvPolynomialInProof_136 (o : AllData) : PureShimura.mvPolynomialInProof_2.SubringCharZeroCondition_3 :=
  mvPolynomialInProof_261 o (canonicalHeights_7 o) (lieLieTheor o) (mvPolynomialInProof_75 o) (mvPolynomialInProof_68 o) (mvPolynomialInProof_233 o)
theorem mvPolynomialInProof_330 (_o : AllData) : PureShimura.mvPolynomialInProof_2.SubmoduleMatrixBinaryPolynomial :=
  PureShimura.mvPolynomialInProof_2.mulEqDiagonal
theorem submoduleMatrix_38 (o : AllData) : SiegelModularVarieties.F.submoduleMatrix_16 :=
  SiegelModularVarieties.F.submoduleMatrix_57 (submoduleMatrix_29 o)
theorem mvPolynomialInProof_251 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsSubringCondition :=
  PureShimura.mvPolynomialInProof_2.evalGt
theorem mvPolynomialCanonicalHeights (o : AllData) : PureShimura.CharZeroFamCondition_2 :=
  mvPolynomialInProof_251 o (canonicalHeights_7 o) (mvPolynomialInProof_68 o)
theorem lieSubringLie (o : AllData) : PureShimura.MonodromyFramework.CharZeroCardCondition :=
  PureShimura.MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.isIntegralIdeal (lieInProof_11 o) (lieInProof_10 o) (lieInProof_14 o) (subringLie_2 o)
theorem lieSubring (o : AllData) : PureShimura.MonodromyFramework.SubringMatrixCondition :=
  PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory.analyticAtLeTrans (lieInProof_11 o) (lieInProof_10 o) (lieSubringLie o)
theorem subringInProof_96 (o : AllData) : PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.CastGtAtTopCondition :=
  PureShimura.AutomorphicForms.P.addBoundSubring_2 (subringInProof_46 o) (lieTheor o) (lieLieTheor_3 o) (lieInProof_11 o) (subringLie o) (canonicalHeights_7 o)
theorem subringInProof_102 (o : AllData) : PureShimura.AutomorphicForms.ComputableUniformlyCondition :=
  PureShimura.AutomorphicForms.Y.uniformPoints_21 (lieLieTheor_3 o) (subringInProof_46 o)
theorem subringInProof_137 (o : AllData) : PureShimura.AutomorphicForms.Y.SubmoduleSubmoduleSubMembership :=
  PureShimura.AutomorphicForms.Y.redSubMembership (lieTheorSubring o) (lieLieTheor_3 o) (canonicalHeights_7 o) (lieHcMin o) (canonicalHeightsMvPolynomial_2 o) (subringInProof_46 o) (subringInProof_52 o) (subringInProof_88 o)
theorem subringInProof_70 (o : AllData) : PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction :=
  PureShimura.AutomorphicForms.Y.inlBoth (subringInProof_137 o)
theorem subringInProof_127 (o : AllData) : PureShimura.AutomorphicForms.IsDomainIsIntegrallyClosedCondition :=
  PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.conclusionInProof (submoduleMatrixIdealCondition o) (submoduleMatrix_44 o) (submoduleMatrix_59 o) (subringInProof_115 o)
theorem subringInProof_120 (o : AllData) : PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.LinearIndependentMvPolynomial :=
  PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.singleMembershipToSubmodule (submoduleMatrixIdealCondition o) (subringInProof_115 o) (subringInProof_127 o)
theorem subringInProof_106 (o : AllData) : PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.CardLinearIndependentCondition :=
  PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.addBoundMvPolynomial_2 (lieTheor o) (canonicalHeights_7 o) (lieLieTheor o) (subringLie o) (lieSubringLie o) (lieSubring o) (subringInProof_52 o) (subringInProof_96 o) (subringInProof_87 o) (subringInProof_102 o) (subringInProof_123 o) (subringInProof_70 o) (subringInProof_120 o)
theorem subringSubgroupZMod (o : AllData) : PureShimura.SubringBaseCondition :=
  PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.algebraMapIdentity (subringInProof_106 o)
theorem mvPolynomialInProof_552 (o : AllData) : PureShimura.mvPolynomialInProof_2.InlIdentityUnivCondition :=
  (mvPolynomialInProof_330 o (submoduleMatrix_29 o) (submoduleMatrix_38 o) (submoduleMatrix_40 o) (submoduleMatrixHselfUnfold o) (binaryPolynomial_2 o) (canonicalHeights_7 o) (lieLieTheor o) (lieHcMin o) (submoduleMatrixCanonicalHeights o) (mvPolynomialCanonicalHeights o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_68 o) (mvPolynomialInProof_69 o) (mvPolynomialInProof_136 o)).1 (subringSubgroupZMod o)
theorem mvPolynomialSubmoduleMatrix_6 (o : AllData) : PureShimura.G.ForAllDataOverCondition :=
  PureShimura.mvPolynomialInProof_2.matrixAckMembership (submoduleMatrix_29 o) (submoduleMatrix_40 o) (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (binaryPolynomial_2 o) (lieInProof_11 o) (canonicalHeights_7 o) (lieLieTheor_2 o) (lieHcMin o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_68 o) (mvPolynomialInProof_69 o) (mvPolynomialInProof_136 o) (fun _ => (mvPolynomialInProof_552 o))
theorem submoduleMatrix_68 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_43
theorem coefficientNormHselfUnfold (_o : AllData) : SiegelModularVarieties.ElimPolynomialCondition :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.embInProof
theorem submoduleMatrix_93 (o : AllData) : PureShimura.MonodromyFramework.SubmoduleConditionUniformBounds_2 :=
  PureShimura.MonodromyFramework.subringCore (submoduleMatrix_68 o) (coefficientNormHselfUnfold o)
theorem allDataHleft (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleMatrixSubmoduleCondition :=
  PureShimura.MonodromyFramework.existsBallAnalyticOnNhdMetric
theorem allDataCoordsSubalgebra (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_15 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.tSubCoeff
theorem denSymAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.AnalyticAtInjectiveCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hleftInProof
theorem coordsSubalgebraInlInr (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IsOpenAnalyticOnNhdCondition_3 :=
  allDataCoordsSubalgebra o (denSymAllData o)
theorem coordsSubalgebraAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.InlInrElimCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.coordsSubalgebra
theorem inlInr_41 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.inlInr_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.R.inlInr_30
theorem inlInrPowBound (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_9 :=
  coordsSubalgebraAllData o (inlInr_41 o)
theorem elimCondition_4 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.ElimCondition_3 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.elimCondition_2
theorem topLieAllData (o : AllData) : PureShimura.MonodromyFramework.SubmoduleSubmonoidMatrixCondition :=
  allDataHleft o (submoduleMatrix_68 o) (coordsSubalgebraInlInr o) (inlInrPowBound o) (elimCondition_4 o)
theorem matrixElimTopLie (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleMatrixSubmoduleCondition_2 :=
  PureShimura.MonodromyFramework.matrixElim_3
theorem allDataDenSym (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.addSubgroupToAffine :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.analyticAtAnalyticAt
theorem allDataFderivGt (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.PolynomialMvPolynomialCondition_4 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.fractionRingMvPolynomial
theorem topLie (o : AllData) : PureShimura.MonodromyFramework.SubmoduleSubmonoidMatrixCondition_2 :=
  matrixElimTopLie o (allDataDenSym o) (submoduleMatrix_68 o) (allDataFderivGt o)
theorem memSubmoduleTopLie (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleSubmonoidMatrixCondition_8 :=
  PureShimura.MonodromyFramework.memSubmodule
theorem idealConditionIdealCondition (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.U1Impl :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hfInProof
theorem topLie_4 (o : AllData) : PureShimura.MonodromyFramework.SubmoduleSubmonoidMatrixCondition_3 :=
  memSubmoduleTopLie o (idealConditionIdealCondition o) (denSymAllData o)
theorem hconnAllData (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleSizeNumberFieldCondition :=
  PureShimura.MonodromyFramework.hconnInProof
theorem powBoundAllData (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialAlgebraicNumbers :=
  PureShimura.MonodromyFramework.denSymInlInr_3
theorem powBoundInProof_1620 (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_7 :=
  PureShimura.MonodromyFramework.connectedComponentInSubsetMem
theorem powBoundFderivGt (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleSubalgebraSubringCondition :=
  PureShimura.MonodromyFramework.exactsSubmoduleIdentity
theorem submoduleSubIff (o : AllData) : PureShimura.MonodromyFramework.MatrixIntermediateFieldCondition :=
  powBoundInProof_1620 o (powBoundFderivGt o)
theorem powBoundFderivGt_2 (_o : AllData) : PureShimura.MonodromyFramework.InlInrSubmoduleMatrixCondition :=
  PureShimura.MonodromyFramework.powBoundInProof_151
theorem fderivGtPowBound (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.InlInrSubmoduleCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.fderivGt_2
theorem inlInrSubmoduleMatrix_4 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.AlgebraicNumbersIsCMCondition_2 :=
  fderivGtPowBound o (inlInr_41 o) (allDataFderivGt o)
theorem inlInrSubmoduleMatrix_6 (o : AllData) : PureShimura.MonodromyFramework.SubmoduleSubmonoidMatrixCondition_7 :=
  powBoundFderivGt_2 o (inlInr_41 o) (submoduleMatrix_68 o) (coordsSubalgebraInlInr o) (inlInrPowBound o) (inlInrSubmoduleMatrix_4 o)
theorem hchainDerivMatrixCondition (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleSubmonoidMatrixCondition_4 :=
  PureShimura.MonodromyFramework.inlInrSubmoduleMatrix
theorem hchainDeriv_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.InlInrSubmoduleMatrixCondition_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hchainDeriv
theorem hchainDeriv_4 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixCondition_31 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.subringIdentitySingle
theorem submoduleMatrixIdealCondition_5 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.U2Impl :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.analyticAtMemSingleton
theorem hchainDerivConstantZero (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPowerSeriesCondition_2 :=
  hchainDeriv_4 o (idealConditionIdealCondition o) (submoduleMatrixIdealCondition_5 o)
theorem hchainDeriv_5 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.InlInrSubmoduleMatrixCondition_3 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.cardBoundMaps
theorem hchainDerivInlInr (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPowerSeriesCondition_3 :=
  hchainDeriv_5 o (idealConditionIdealCondition o) (inlInr_41 o) (submoduleMatrix_68 o)
theorem hchainDeriv_3 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.ConstantZeroMatrixCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hbasisSubmodule
theorem constantZeroInProof_5 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.constantZeroImpl :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.constantZeroInProof_2
theorem hchainDerivConstantZero_2 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPowerSeriesCondition_4 :=
  hchainDeriv_3 o (constantZeroInProof_5 o)
theorem hchainDerivInlInr_2 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.B1Impl :=
  hchainDeriv_2 o (inlInr_41 o) (submoduleMatrix_68 o) (hchainDerivConstantZero o) (hchainDerivInlInr o) (hchainDerivConstantZero_2 o)
theorem hDrestrictAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.ConstantZeroIdealIdentityCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hDrestrict_2
theorem constantZeroCoreMon (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.B2Impl :=
  hDrestrictAllData o (idealConditionIdealCondition o) (submoduleMatrixIdealCondition_5 o) (constantZeroInProof_5 o) (hchainDerivConstantZero o)
theorem hconnKeyAllData_2 (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleInrCondition :=
  PureShimura.MonodromyFramework.idealIdentitySym
theorem hconnKey_3 (o : AllData) : PureShimura.MonodromyFramework.MvPowerSeriesToRealCondition :=
  hconnKeyAllData_2 o (idealConditionIdealCondition o)
theorem hconnKey_2 (_o : AllData) : PureShimura.MonodromyFramework.MvPowerSeriesElimCondition :=
  PureShimura.MonodromyFramework.elimProdSumType
theorem hconnKeyTopLie (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleSubmonoidMatrixCondition_6 :=
  PureShimura.MonodromyFramework.unfoldIdealIdentity
theorem hconnKeyTopLie_2 (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_14 :=
  PureShimura.MonodromyFramework.H.hconnKey
theorem subringLieSubmoduleCondition (o : AllData) : PureShimura.MonodromyFramework.AddSubgroupCardCondition :=
  hconnKeyTopLie_2 o (powBoundFderivGt o)
theorem topLieHconnKey (o : AllData) : PureShimura.MonodromyFramework.LieCastCondition :=
  hconnKeyTopLie o (idealConditionIdealCondition o) (subringLieSubmoduleCondition o)
theorem topLie_2 (o : AllData) : PureShimura.MonodromyFramework.SubringPullCondition :=
  hconnAllData o (powBoundAllData o) (submoduleSubIff o) (inlInrSubmoduleMatrix_6 o) (hchainDerivMatrixCondition o) (hchainDerivInlInr_2 o) (constantZeroCoreMon o) (hconnKey_3 o) (hconnKey_2 o) (topLieHconnKey o)
theorem lieCanonicalHeights_2 (o : AllData) : PureShimura.F.LieValuationPrimesCondition :=
  PureShimura.L.valuationPrimesSubmoduleSubmodule (lieInProof_11 o) (lieInProof_10 o) (lieLieTheor o) (lieLieTheor_2 o)
theorem centerInvariantSubmoduleMatrix (_o : AllData) : PureShimura.MonodromyFramework.HImageDisjointSubringCondition :=
  PureShimura.MonodromyFramework.keyHconn
theorem centerInvariantSubmoduleMatrix_2 (_o : AllData) : PureShimura.MonodromyFramework.HImageDisjointSubfieldCondition :=
  PureShimura.MonodromyFramework.centerInvariant
theorem submoduleMatrix_90 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_31 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_62
theorem submoduleMatrix_83 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixPosDefCondition_5 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.isHermitianIsHermitian
theorem submoduleMatrix_69 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_9 :=
  submoduleMatrix_90 o (idealConditionIdealCondition o) (submoduleMatrixIdealCondition_5 o) (submoduleMatrix_83 o)
theorem allDataLoc (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_3 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleBasisOfPid
theorem equivPermSubgroup (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialAnalyticOnNhdCondition_2 :=
  PureShimura.MonodromyFramework.P.memValuationBound
theorem equivPermSubgroup_2 (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_11 :=
  PureShimura.MonodromyFramework.H.isPreconnectedLoc
theorem allDataHconnKey (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialIsConnectedCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.isPathConnectedIsConnected
theorem equivPerm_12 (o : AllData) : PureShimura.MonodromyFramework.MatrixIntermediateFieldCondition_3 :=
  equivPermSubgroup_2 o (allDataHconnKey o)
theorem subgroupInProof_59 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.DifferentiableOnMapsToCondition_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.htLeAntisymm
theorem subgroupInProof_56 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_5 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.mulGt_7
theorem subgroupInProof_58 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.ModelClosedConditionCondition_2 :=
  subgroupInProof_59 o (subgroupInProof_56 o)
theorem haveIConvex_3 (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_25 :=
  PureShimura.MonodromyFramework.P.isOpenIsOpenLt
theorem haveIConvex_2 (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_18 :=
  PureShimura.MonodromyFramework.H.haveIConvex
theorem haveIConvex_4 (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_19 :=
  PureShimura.MonodromyFramework.H.memBallSelfSwap
theorem haveIConvexEquivPerm_2 (o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_5 :=
  haveIConvex_4 o (powBoundFderivGt o)
theorem haveIConvexEquivPerm_3 (o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_4 :=
  haveIConvex_2 o (powBoundFderivGt o) (haveIConvexEquivPerm_2 o)
theorem haveIConvexEquivPerm (o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_12 :=
  haveIConvex_3 o (powBoundFderivGt o) (haveIConvexEquivPerm_3 o)
theorem hImageDisjointSubmoduleMatrix (o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_9 :=
  equivPermSubgroup o (equivPerm_12 o) (subringLieSubmoduleCondition o) (subgroupInProof_58 o) (haveIConvexEquivPerm o)
theorem hconnLocHImageDisjoint (_o : AllData) : PureShimura.MonodromyFramework.LiftExpConditionCondition :=
  PureShimura.MonodromyFramework.hconnLoc
theorem hImageDisjointSubmoduleMatrix_2 (o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_6 :=
  hconnLocHImageDisjoint o (subringLieSubmoduleCondition o)
theorem hImageDisjoint_2 (o : AllData) : PureShimura.MonodromyFramework.hImageDisjoint :=
  centerInvariantSubmoduleMatrix_2 o (idealConditionIdealCondition o) (submoduleMatrix_69 o) (allDataLoc o) (hImageDisjointSubmoduleMatrix o) (hImageDisjointSubmoduleMatrix_2 o)
theorem subgroupSubring_2 (o : AllData) : PureShimura.MonodromyFramework.MvPolynomialIsConnectedCondition_2 :=
  centerInvariantSubmoduleMatrix o (idealConditionIdealCondition o) (submoduleMatrixIdealCondition_5 o) (hImageDisjoint_2 o)
theorem subgroupSubring (o : AllData) : PureShimura.MonodromyFramework.SubringSubmoduleConditionCondition_2 :=
  PureShimura.MonodromyFramework.FderivConstAddOfLinearEquivTheory.subgroupZMod_3 (idealConditionIdealCondition o)
theorem subgroupInProof_49 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.DifferentiableOnMapsToCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.huPairIdentity
theorem subringInProof_139 (o : AllData) : PureShimura.AutomorphicForms.MapsToAnalyticOnNhdCondition :=
  PureShimura.MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.subringInProof_42 (lieInProof_11 o) (lieInProof_10 o) (subringLie_2 o) (subgroupInProof_49 o)
theorem subgroupSubringSubring (o : AllData) : PureShimura.MonodromyFramework.SubringSubmoduleConditionCondition :=
  subgroupSubring o (subringInProof_139 o)
theorem submoduleCondition_17 (o : AllData) : PureShimura.MonodromyFramework.SubmoduleCondition_7 :=
  PureShimura.MonodromyFramework.optionEquivLeftEqZero (canonicalHeights_7 o) (lieCanonicalHeights_2 o) (subgroupSubring_2 o) (subgroupSubringSubring o)
theorem topLie_3 (o : AllData) : PureShimura.MonodromyFramework.HImageDisjointAckConditionCondition :=
  PureShimura.MonodromyFramework.top (lieCanonicalHeights_2 o) (lieInProof_11 o) (lieInProof_10 o)
theorem subringLieInlInr (o : AllData) : PureShimura.MonodromyFramework.BallSubmoduleSubmoduleCondition :=
  PureShimura.MonodromyFramework.FderivConstAddOfLinearEquivTheory.rowIdentity (subringLie o)
theorem lieUniformBounds (o : AllData) : PureShimura.MonodromyFramework.UniformBoundsMatrixCondition :=
  PureShimura.MonodromyFramework.mvPolynomialLeValuationSubring (lieInProof_11 o)
theorem uniformBoundsUniformBounds (_o : AllData) : OptimalSubvarieties.UniformizingMaps.IsOpenConvexCondition_2 :=
  OptimalSubvarieties.UniformizingMaps.P.analyticAtAnalyticAtConst
theorem allDataKeyHconn_2 (_o : AllData) : OptimalSubvarieties.UniformizingMaps.MvPolynomialElimCardCondition :=
  OptimalSubvarieties.UniformizingMaps.elimMvPolynomial_2
theorem uniformBounds_32 (o : AllData) : PureShimura.MonodromyFramework.UniformBoundsImpl :=
  lieUniformBounds o (uniformBoundsUniformBounds o) (allDataKeyHconn_2 o) (lieSubringLie o)
theorem inlInrSubring (_o : AllData) : PureShimura.MonodromyFramework.InlInrSubringCondition :=
  PureShimura.MonodromyFramework.mulEqPosDef
theorem subringInProof_114 (o : AllData) : PureShimura.AutomorphicForms.AtTopDetCondition :=
  PureShimura.AutomorphicForms.P.addBoundSubring (subringInProof_46 o) (lieTheor o) (lieLieTheor_3 o) (lieInProof_11 o) (subringLie o) (canonicalHeights_7 o)
theorem hcoordEach_6 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.hcoordEach :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hcoordEach_4
theorem allDataHsurjHball (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldLamCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.R.isDomainMvPolynomial
theorem hsurjHball_2 (_o : AllData) : PureShimura.MonodromyFramework.HscalarIdealCondition :=
  PureShimura.MonodromyFramework.hsurjHball
theorem hscalarAllData (_o : AllData) : PureShimura.MonodromyFramework.ZeroLocusCondition :=
  PureShimura.MonodromyFramework.elimFiniteSubcoverMemI
theorem hscalarInProof_7 (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialEvalCondition_15 :=
  PureShimura.MonodromyFramework.polynomialDerivative_2
theorem submoduleSubIff_2 (o : AllData) : PureShimura.MonodromyFramework.SubmoduleCharZeroCondition_2 :=
  hscalarInProof_7 o (allDataDenSym o) (denSymAllData o)
theorem hscalarHsurjHball_2 (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialEvalCondition_12 :=
  PureShimura.MonodromyFramework.mvPolynomialEval_7
theorem hscalarHsurjHball_3 (o : AllData) : PureShimura.MonodromyFramework.MvPolynomialEvalCondition_16 :=
  hscalarAllData o (submoduleSubIff_2 o) (hscalarHsurjHball_2 o)
theorem hscalarInProof_4 (o : AllData) : PureShimura.MonodromyFramework.hscalarImpl :=
  hsurjHball_2 o (allDataHconnKey o) (hscalarHsurjHball_3 o)
theorem hcoordEachHscalar (o : AllData) : PureShimura.MonodromyFramework.MatrixOptCondition :=
  PureShimura.MonodromyFramework.coeffNeEval (elimCondition_4 o) (allDataFderivGt o) (hcoordEach_6 o) (allDataHsurjHball o) (hscalarInProof_4 o)
theorem inlInrLieTheor (o : AllData) : PureShimura.MonodromyFramework.ClosureIsPreconnectedCondition :=
  inlInrSubring o (idealConditionIdealCondition o) (submoduleMatrixIdealCondition_5 o) (inlInr_41 o) (lieTheor o) (lieLieTheor_3 o) (subringInProof_114 o) (lieSubringLie o) (lieSubring o) (hcoordEachHscalar o)
theorem submoduleMatrixSubringLie (o : AllData) : PureShimura.SequenceOfBlowupsCondition :=
  submoduleMatrix_93 o (subringLie o) (topLieAllData o) (topLie o) (topLie_4 o) (topLie_2 o) (submoduleCondition_17 o) (topLie_3 o) (subringLieInlInr o) (uniformBounds_32 o) (inlInrLieTheor o)
theorem lieTheorHscalar_2 (o : AllData) : PureShimura.G.MetricBallCondition_2 :=
  PureShimura.naturalInProof_48.metricBall (coefficientNormHselfUnfold o) (lieTheor o) (lieLieTheor_3 o)
theorem binaryPolynomialCanonicalHeights (o : AllData) : PureShimura.G.BaseConditionSubmoduleCondition :=
  PureShimura.TorCondition.submoduleSubmoduleIdentity_3 (binaryPolynomial_2 o) (canonicalHeights_7 o) (lieLieTheor_2 o) (lieHcMin o) (submoduleMatrixCanonicalHeights o)
theorem submoduleMatrixExpIdentity (o : AllData) : PureShimura.G.UniqCondition :=
  PureShimura.G.aMemIntermediateField (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (submoduleMatrix_29 o) (coefficientNormHselfUnfold o)
theorem expIdentityFderivIdentity_2 (_o : AllData) : PureShimura.G.MatrixConditionCondition_8 :=
  PureShimura.G.autExpIdentity
theorem expIdentityFderivIdentity (_o : AllData) : PureShimura.G.AnalyticAtHasDerivAtCondition :=
  PureShimura.G.HasDerivAtOfTendstoUniformlyOnDistTheory.expIdentity_11
theorem fderivIdentitySubmoduleMatrix (o : AllData) : PureShimura.G.RelAevalAllRelData :=
  PureShimura.G.ExistsLtSeriesLengthEqHeightHeightTheory.fderivIdentity_3 (submoduleMatrix_34 o) (submoduleMatrixCoefficientNorm o)
theorem matrixCondition_36 (o : AllData) : PureShimura.G.MatrixCondition_13 :=
  expIdentityFderivIdentity_2 o (allDataHcomapRange o) (expIdentityFderivIdentity o) (fderivIdentitySubmoduleMatrix o)
theorem idealIdentityLieTheor (o : AllData) : PureShimura.G.ValuationConditionInlCondition :=
  PureShimura.G.idealIdentity (lieTheor o) (lieLieTheor_3 o) (subringInProof_114 o) (lieSubringLie o) (lieSubring o)
theorem submoduleMatrixHcoordEach_3 (o : AllData) : PureShimura.G.ValuationConditionSubCondition :=
  PureShimura.MonodromyFramework.freeAlgebraLePow (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (allDataFderivGt o) (hcoordEach_6 o) (allDataHsurjHball o) (hscalarInProof_4 o) (allDataKeyHconn_2 o) (subringLie o) (uniformBounds_32 o)
theorem lieTheorHscalar (o : AllData) : PureShimura.G.MinpolyIdentityFderivGtCondition :=
  PureShimura.naturalInProof_48.analyticAtEqFderivGt (lieLieTheor o) (lieTheor o) (lieLieTheor_3 o) (lieTheorSubring_2 o)
theorem relLieTheor (o : AllData) : PureShimura.G.MvPolynomialCardCondition :=
  PureShimura.G.LtPowSelfAddOneLeExpTheory.rel (lieTheor o) (subringInProof_46 o) (canonicalHeights_7 o) (subringSubgroupZMod o) (submoduleMatrixCanonicalHeights o)
theorem matrixConditionSubringLie (o : AllData) : PureShimura.G.IdealMvPolynomialCondition_8 :=
  submoduleMatrixExpIdentity o (matrixCondition_36 o) (subringLie o) (idealIdentityLieTheor o) (submoduleMatrixHcoordEach_3 o) (lieTheorHscalar o) (lieTheorHscalar_2 o) (relLieTheor o) (binaryPolynomialCanonicalHeights o) (submoduleMatrixSubringLie o) (submoduleMatrixCanonicalHeights o) (canonicalHeights_7 o) (lieHcMin o)
theorem mvPolynomialSubmoduleMatrix_3 (o : AllData) : PureShimura.SubComapBoundInfLeDepData :=
  mvPolynomialSubmoduleMatrix_6 o (subringSubgroupZMod o) (submoduleMatrixSubringLie o) (submoduleMatrixCanonicalHeights o) (mvPolynomialCanonicalHeights o) (lieTheorHscalar_2 o) (binaryPolynomialCanonicalHeights o) (matrixConditionSubringLie o)
theorem mvPolynomialSubmoduleMatrix (o : AllData) : PureShimura.BaseSubalgebraCondition :=
  (mvPolynomialInProof_330 o (submoduleMatrix_29 o) (submoduleMatrix_38 o) (submoduleMatrix_40 o) (submoduleMatrixHselfUnfold o) (binaryPolynomial_2 o) (canonicalHeights_7 o) (lieLieTheor o) (lieHcMin o) (submoduleMatrixCanonicalHeights o) (mvPolynomialCanonicalHeights o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_68 o) (mvPolynomialInProof_69 o) (mvPolynomialInProof_136 o)).2
theorem lieHcMin_2 (o : AllData) : PureShimura.F.LieSubmoduleSubmoduleCondition_3 :=
  PureShimura.L.subAddCancelAddMem (lieInProof_11 o) (lieInProof_10 o) (lieLieTheor o)
theorem subringCount (o : AllData) : PureShimura.AnalyticAtFderivCondition :=
  PureShimura.AutomorphicForms.B.existsSubmoduleDual (subringInProof_128 o)
theorem countCount (_o : AllData) : PureShimura.N.onePosMvPolynomial :=
  PureShimura.N.EventuallyNhdsIffBallGermTheory.countImpl
theorem countInProof_5 (_o : AllData) : SiegelModularVarieties.CountImpl.ClosureAnalyticAtCondition :=
  SiegelModularVarieties.CountImpl.keyNotExists
theorem sliceLieTheor (_o : AllData) : PureShimura.N.SubringSubringExtCondition :=
  PureShimura.N.IsNilpotentMulLeftMapNhdsEqOfEquivTheory.slice
theorem lieTheorHsRange (o : AllData) : PureShimura.N.SubringExtCondition :=
  sliceLieTheor o (lieTheor o) (lieLieTheor_3 o) (lieTheorSubring_2 o)
theorem hsRangeCountCount (_o : AllData) : PureShimura.N.AnalyticOnNhdMetricCondition :=
  PureShimura.N.ThickeningClosedBallGeneralizedTheory.valuationLePow
theorem hsRangeCountCount_2 (_o : AllData) : PureShimura.N.AnalyticOnNhdMetricCondition_2 :=
  PureShimura.N.ThickeningClosedBallGeneralizedTheory.hsRange
theorem countCountCount (o : AllData) : PureShimura.IsAlgClosedIdealCondition :=
  countCount o (countInProof_5 o) (submoduleMatrixHselfUnfold o) (lieLieTheor_3 o) (lieTheorSubring_2 o) (lieTheorHsRange o) (hsRangeCountCount o) (hsRangeCountCount_2 o)
theorem canonicalHeightsSubgroupZMod_2 (o : AllData) : PureShimura.F.LieArithmeticActionCondition :=
  PureShimura.TorCondition.mulIdentityAndCongrRight (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin o) (submoduleMatrixCanonicalHeights o)
theorem coefficientNormHselfUnfold_5 (_o : AllData) : SiegelModularVarieties.CharZeroMvPolynomialCondition_3 :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.intermediateFieldAdjoin_2
theorem coefficientNormHselfUnfold_2 (o : AllData) : SiegelModularVarieties.MvPolynomialSubmoduleCondition :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.elimHGdefMap (coefficientNormHselfUnfold_5 o) (coefficientNormHselfUnfold o)
theorem submoduleConditionLieTheor (o : AllData) : PureShimura.F.LieCastCondition :=
  PureShimura.SubmoduleCondition_4.linearIndependentIff (coefficientNormHselfUnfold_2 o) (lieLieTheor o) (lieLieTheor_2 o) (lieTheor o) (lieLieTheor_3 o)
theorem submoduleConditionSpanIff (o : AllData) : PureShimura.F.T2Impl :=
  PureShimura.SubmoduleCondition_4.spanIff (lieLieTheor o) (lieHcMin_2 o) (lieTheor o) (lieLieTheor_3 o) (submoduleMatrixCanonicalHeights o) (submoduleMatrixSubringLie o) (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (submoduleMatrix_29 o) (canonicalHeightsSubgroupZMod_2 o) (submoduleConditionLieTheor o)
theorem submoduleConditionSubringCount (o : AllData) : PureShimura.NumberFieldSubmoduleCondition :=
  PureShimura.SubmoduleCondition_4.replaceThreePos (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin_2 o) (submoduleMatrixCanonicalHeights o) (lieTheorSubring o) (subringCount o) (findLie o) (countCountCount o) (canonicalHeightsSubgroupZMod_2 o) (submoduleConditionSpanIff o)
theorem uniformBounds_53 (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleConditionUniformBounds :=
  PureShimura.MonodromyFramework.uniformBounds_29
theorem fillHnorm_3 (_o : AllData) : PureShimura.MonodromyFramework.HscalarEmptyCondition :=
  PureShimura.MonodromyFramework.eqEmptyOrNonemptyLoc
theorem allDataKeyHconn_3 (o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_15 :=
  fillHnorm_3 o (subringLieSubmoduleCondition o)
theorem fillHnorm_2 (_o : AllData) : PureShimura.MonodromyFramework.HcoordEachHscalarCondition :=
  PureShimura.MonodromyFramework.mvPolynomialZeroLocus
theorem fillHnormHcoordEach (_o : AllData) : PureShimura.MonodromyFramework.IdealMvPolynomialCondition_27 :=
  PureShimura.MonodromyFramework.fillHnorm
theorem fillHnormHcoordEach_2 (o : AllData) : PureShimura.MonodromyFramework.FrameCondition_2 :=
  fillHnormHcoordEach o (submoduleMatrixIdealCondition o) (allDataHsurjHball o)
theorem allDataKeyHconn (o : AllData) : PureShimura.MonodromyFramework.IdealMvPolynomialCondition_16 :=
  fillHnorm_2 o (elimCondition_4 o) (allDataFderivGt o) (powBoundAllData o) (submoduleSubIff o) (subringLieSubmoduleCondition o) (hcoordEach_6 o) (hscalarInProof_4 o) (fillHnormHcoordEach_2 o)
theorem uniformBoundsSubringLie (o : AllData) : PureShimura.TorCondition :=
  uniformBounds_53 o (subringLie o) (lieSubringLie o) (allDataKeyHconn_2 o) (allDataKeyHconn_3 o) (allDataKeyHconn o) (submoduleCondition_17 o) (uniformBounds_32 o)
theorem keepCondition_2 (o : AllData) : GivenLeafTheory.KeepCondition :=
  ⟨(mvPolynomialSubmoduleMatrix_3 o), (mvPolynomialSubmoduleMatrix o), (submoduleConditionSubringCount o), (submoduleMatrixCanonicalHeights o), (subringSubgroupZMod o), (submoduleMatrixSubringLie o), (uniformBoundsSubringLie o), (countCountCount o)⟩

theorem generalType_2 : PureShimura.SubComapBoundInfLeDepData := (keepCondition_2 ⟨⟩).1
theorem both : GivenLeafTheory.KeepCondition := keepCondition_2 ⟨⟩

end PureShimuraInputs
