import P.SiegelModularVarieties.PureShimuraAssembly.TopLie
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ExplicitInequalities
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.SubgroupTop
import P.PadicFrobeniusMethod.EffectiveInputBounds.Filter
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SelGrp2
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.SelGrp
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.SelGrp2
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.MatrixSubring
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring5
import P.PadicFrobeniusMethod.EffectiveSizeLevels.LeRflUnit
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SelNat
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.SelSubmodule
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SelDen2
import P.PadicFrobeniusMethod.EffectiveSizeLevels.InstMaxM
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringInstMax
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.GrpGrp
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SuccPosElimBound
import P.PadicFrobeniusMethod.FrobeniusDeformations.MatrixSubringNatMap
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.ValuationBoundInlInr
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.MorGt
import P.PadicFrobeniusMethod.EffectiveInputBounds.FactorialBoundRel
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.Exponentiation
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.CardValuationBound
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SelSubfieldNat
import P.PadicFrobeniusMethod.EffectiveSizeLevels.NormIdentityIdealIdentity
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MvPolynomialTop2
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MulMemTop
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring4
import P.PadicFrobeniusMethod.EffectiveSizeLevels.FactorialTor
import P.PadicFrobeniusMethod.WeightSupportedMatrices.EnvRec
import P.PadicFrobeniusMethod.EffectiveInputBounds.NatIdealIdentity
import P.PadicFrobeniusMethod.EffectiveInputBounds.FibElimBound
import P.PadicFrobeniusMethod.EffectiveInputBounds.GrpRat
import P.PadicFrobeniusMethod.EffectiveInputBounds.FactorialPosReplace
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SelGrp
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SelGood
import P.PadicFrobeniusMethod.EffectiveSizeLevels.TwoPosMono
import P.PadicFrobeniusMethod.EffectiveSizeLevels.OnePosLift
import P.PadicFrobeniusMethod.EffectiveSizeLevels.OnePosRange
import P.PadicFrobeniusMethod.EffectiveSizeLevels.OnePosMatrix
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.DiagonalPowDiagonalApplyEq
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.SelPara
import P.PadicFrobeniusMethod.EffectiveInputBounds.AddBoundSel
import P.PadicFrobeniusMethod.EffectiveInputBounds.CardDistinctFinsuppLapply
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringReg
import P.PadicFrobeniusMethod.EffectiveSizeLevels.RedPos
import P.PadicFrobeniusMethod.EffectiveSizeLevels.PosSel
import P.PadicFrobeniusMethod.EffectiveSizeLevels.RedColIdentity
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringAbsLe
import P.PadicFrobeniusMethod.EffectiveSizeLevels.OnePosBase
import P.PadicFrobeniusMethod.EffectiveInputBounds.UniformPointsNat
import P.PadicFrobeniusMethod.EffectiveSizeLevels.OnePosElimBound
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.FactorialMulPos
import P.PadicFrobeniusMethod.EffectiveSizeLevels.IntermediateFieldAdjoin
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SepFin
import P.PadicFrobeniusMethod.EffectiveSizeLevels.GamTraceEnd
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.ZModProveClosedDistanceConstraints
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.MatrixSubringNat
import P.PadicFrobeniusMethod.FrobeniusDeformations.OverExponentiation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
namespace PureShimuraProof
variable [PureShimuraBounds.EffectiveWitnesses.filterInProof_5]
theorem filterSubalgebra (o : AllData) : PureShimura.E.MatrixTopCondition_2 :=
  PureShimuraBounds.EffectiveWitnesses.filterInProof_5.ch
theorem subalgebraInProof_239 (_o : AllData) : PureShimura.SpecialPointFrobenius.SubgroupZModModelCondition_5 :=
  PureShimura.SpecialPointFrobenius.intermediateFieldAdjoin_28
theorem submoduleInProof_522 (_o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_4 :=
  PureShimura.FrobeniusLifts.instMaxMinpolyIdentity
theorem submoduleInProof_609 (_o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_9 :=
  PureShimura.FrobeniusLifts.onePosMinpolyIdentity
theorem submoduleSubalgebra_5 (_o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_6 :=
  PureShimura.FrobeniusLifts.instMaxElim
theorem submoduleSubmoduleSubalgebra_28 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_12 :=
  PureShimura.PadicFrobenius.submoduleInProof_18.matrixSubringNat (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o)
theorem subalgebraSubmoduleCompletion_5 (_o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_2 :=
  PureShimura.FrobeniusLifts.instMaxValuationBound
theorem subalgebraInProof_205 (_o : AllData) : PureShimura.ChevalleyGroups.MvPolynomialTopCondition_36 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt (subalgebraInProof_63 ‹_›) (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).lang
theorem subalgebraInProof_197 (_o : AllData) : PureShimura.ChevalleyGroups.MvPolynomialTopCondition_23 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt (subalgebraInProof_61 ‹_›) (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).rel
theorem subalgebraInProof_194 (_o : AllData) : PureShimura.ChevalleyGroups.MvPolynomialTopCondition_3 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt (subalgebraInProof_80 ‹_›) (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).aut
theorem filterEnv (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PadicFrobenius.TopMatrixCondition S :=
  PureShimuraBounds.EffectiveWitnesses.filterInProof_5.env S
theorem subalgebraInProof_178 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialPointFrobenius.TopMatrixCondition_2 S :=
  subalgebraInProof_239 o (subgroupZModSubmodule o) (subalgebraInProof_62 o) (subalgebraInProof_55 o) (subalgebraInProof_107 o) (subalgebraInProof_92 o) S (filterEnv o S)
theorem envRecSubalgebra_2 (_o : AllData) : PureShimura.PadicFrobenius.TopConditionCondition_8 :=
  PureShimura.PadicFrobenius.envRec_2
theorem subalgebraInProof_170 (_o : AllData) : PureShimura.SpecialPointFrobenius.SubgroupZModModelCondition_8 :=
  PureShimura.SpecialPointFrobenius.sepFin_2
theorem subalgebraSubgroupZMod_3 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PadicFrobenius.TopMatrixCondition_3 S :=
  subalgebraInProof_170 o (subgroupZModModel o) (subgroupZMod_23 o) (subgroupZModSubmodule o) (subalgebraInProof_62 o) (subalgebraInProof_55 o) (subalgebraInProof_94 o) (subalgebraInProof_107 o) (subalgebraInProof_140 o) S (subalgebraInProof_178 o S)
theorem subalgebraInProof_234 (_o : AllData) : PureShimura.SpecialPointFrobenius.PrimeSubalgebraCondition_2 :=
  PureShimura.SpecialPointFrobenius.gamTraceEnd
theorem subalgebraInProof_207 (_o : AllData) : PureShimura.SpecialPointFrobenius.PrimeMatrixCondition_18 :=
  PureShimura.SpecialPointFrobenius.SubgroupMatRangeMatData.factorialMulPos_2
theorem subalgebraInProof_202 (o : AllData) : PureShimura.SpecialPointFrobenius.MatrixSubringCondition_33 :=
  subalgebraInProof_207 o (subalgebraInProof_89 o) (subalgebraInProof_147 o) (subalgebraInProof_121 o)
theorem subalgebraInProof_261 (_o : AllData) : PureShimura.SpecialPointFrobenius.PrimeMatrixCondition_13 :=
  PureShimura.SpecialPointFrobenius.SubgroupMatRangeMatData.leRflMatrix_2
theorem subalgebraSubmodule_4 (o : AllData) : PureShimura.PadicFrobenius.MatrixSubringCondition_27 :=
  subalgebraInProof_234 o (subalgebraInProof_55 o) (subalgebraInProof_202 o) (subalgebraInProof_261 o)
theorem submoduleSubmoduleSubalgebra_34 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_14 :=
  PureShimura.PadicFrobenius.FrobeniusMatrices.idealIdentityMove (submoduleInProof_522 o) (subalgebraSubmoduleCompletion_5 o) (submoduleSubalgebra_5 o) (pairConditionAllData o)
theorem allDataDualNumber (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_26 :=
  PureShimura.PadicFrobenius.MvPowerSeriesSliceCondition.instMaxM (subalgebraSubmoduleCompletion_5 o)
theorem dualNumberAllData (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_42 :=
  PureShimura.PadicFrobenius.FrobeniusMatrices.idealMemSpanSingletonSelf (pairConditionAllData o)
theorem allData_14 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_39 :=
  PureShimura.PadicFrobenius.R2Impl.onePosLift (pairConditionAllData o) (normIdentityAllData o) (idealSpanIdealIdentity o)
theorem allData_10 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_27 :=
  PureShimura.PadicFrobenius.R2Impl.twoPosMono_2 (pairConditionAllData o) (idealSpanIdealIdentity o)
theorem submoduleSubmoduleSubalgebra_29 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_76 :=
  PureShimura.PadicFrobenius.R2Impl.onePosRange (idealSpanIdealIdentity o)
theorem submoduleSubmoduleSubalgebra_32 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_102 :=
  PureShimura.PadicFrobenius.R2Impl.onePosMatrix (pairConditionAllData o) (idealSpanIdealIdentity o)
theorem submoduleSubmoduleSubalgebra_15 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_41 :=
  PureShimura.PadicFrobenius.FrobeniusMatrices.normIdentityIdealIdentity (submoduleInProof_522 o) (subalgebraSubmoduleCompletion_5 o) (submoduleSubalgebra_5 o) (pairConditionAllData o) (allData_10 o) (submoduleSubmoduleSubalgebra_29 o) (submoduleSubmoduleSubalgebra_32 o)
theorem subalgebraSubmoduleCompletion_4 (_o : AllData) : PureShimura.PadicFrobenius.DetMatrixCondition_3 :=
  PureShimura.PadicFrobenius.ExistsMaximalForSubEqSelfTheory.factorialPosReplace
theorem subalgebraSubmoduleCompletion_2 (o : AllData) : PureShimura.PadicFrobenius.SubalgebraStdCondition :=
  PureShimuraBounds.EffectiveWitnesses.endInProof.topEquivFin (subalgebraCanonicalHeights ‹_›)
theorem subalgebraInProof_173 (_o : AllData) : PureShimura.ChevalleyGroups.MvPolynomialTopCondition_68 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt (subalgebraInProof_135 ‹_›) (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).matrixEqSubmodule
theorem subalgebraDerivationCondition (o : AllData) : PureShimura.PadicFrobenius.B.MvPolynomialTopCondition_124 :=
  PureShimura.PadicFrobenius.B.factorialBoundRel_2 (subalgebraInProof_197 o) (subalgebraInProof_194 o) (subalgebraInProof_173 o) (derivationCondition_4 o) (matrixInProof_401 o)
theorem subalgebraMatrix_13 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_7 :=
  PureShimura.PadicFrobenius.B.memFactorialBound_2 (subalgebraInProof_117 o) (subalgebraSubmoduleCompletion_4 o) (subalgebraSubmoduleCompletion_2 o) (matrixInProof_401 o) (derivationCondition_4 o) (subalgebraDerivationCondition o)
theorem monoSubalgebra (_o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_15 :=
  PureShimura.PadicFrobenius.X.monoInProof_21
theorem subalgebraInProof_196 (o : AllData) : PureShimura.SpecialPointFrobenius.MvPolynomialTopCondition_56 :=
  PureShimura.SpecialPointFrobenius.onePosElimBound (idealSpan_20 o) (idealSpanIdealIdentity o)
theorem subalgebraInProof_216 (_o : AllData) : PureShimura.ChevalleyGroups.MvPolynomialTopCondition_67 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt (subalgebraInProof_137 ‹_›) (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).lb
theorem subalgebraInProof_175 (_o : AllData) : PureShimura.ChevalleyGroups.MvPolynomialTopCondition_24 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt (subalgebraInProof_158 ‹_›) (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).reg
theorem subgroupTopSubalgebra (o : AllData) : PureShimura.PadicEtaleCharts.MvPolynomialTopCondition_107 :=
  PureShimuraBounds.EffectiveWitnesses.subgroupTop (etaleLamLogBound o) (PureShimuraBounds.subalgebraInProof_2.etaleLam (idealSpanIdealIdentity o))
theorem subgroupTopLogBound (o : AllData) : PureShimura.PadicEtaleCharts.MvPolynomialTopCondition_110 :=
  PureShimuraBounds.EffectiveWitnesses.subgroupTop (logBound_437 o) (PureShimuraBounds.subalgebraInProof_2.subalgebraSubmodule_2 (idealSpanIdealIdentity o))
theorem submoduleSubmoduleSubalgebra_16 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_60 :=
  (PureShimura.PadicEtaleCharts.zModProveClosedDistanceConstraints (idealSpanIdealIdentity o) (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (submoduleSubmoduleSubalgebra_34 o) (allDataDualNumber o) (pairConditionAllData o) (dualNumberAllData o) (allData_14 o) (submoduleSubmoduleSubalgebra_15 o) (submoduleSubmoduleSubalgebra_28 o) (subalgebraMatrix_13 o) (monoSubalgebra o) (matrixInProof_401 o) (subalgebraSubmoduleCompletion_4 o) (subalgebraSubmoduleCompletion_2 o) (subalgebraInProof_196 o) (subalgebraInProof_197 o) (subalgebraInProof_194 o) (subalgebraInProof_205 o) (subalgebraInProof_216 o) (subalgebraInProof_175 o) (subalgebraInProof_117 o) (powerSeriesCoefficientNorm o) (subgroupTopSubalgebra o) (subgroupTopLogBound o)).1
theorem subalgebraInProof_257 (o : AllData) : PureShimura.ChevalleyGroups.MvPolynomialTopCondition_130 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt (subalgebraInProof_151 ‹_›) (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).aevalIff_3
theorem subalgebraSubmoduleCompletion (_o : AllData) : PureShimura.ToMonoidHomUnderTheory.SubalgebraMvPolynomialCondition_5 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt (subalgebraInProof_153 ‹_›) (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).fact
theorem subalgebraSubmoduleCompletion_3 (_o : AllData) : PureShimura.ToMonoidHomUnderTheory.SubalgebraMvPolynomialCondition_6 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt (subalgebraSubalgebraRed ‹_›) (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).normLeAdd
theorem subalgebraSelGrp_2 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_61 :=
  PureShimura.PadicFrobenius.hInlGt.matrixSubring_23 (idealSpanIdealIdentity o) (subalgebraInProof_173 o) (subalgebraInProof_257 o) (subalgebraSubmoduleCompletion o) (subalgebraSubmoduleCompletion_3 o)
theorem subalgebraSelGrp (o : AllData) : PureShimura.PadicFrobenius.A.MvPolynomialTopCondition_83 :=
  PureShimura.PadicFrobenius.B.exponentiationInProof (subalgebraInProof_117 o) (subalgebraSubmoduleCompletion_4 o) (subalgebraSubmoduleCompletion_2 o)
theorem selGrpSubalgebraMatrix_2 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_5 :=
  PureShimura.PadicFrobenius.A.selGrp_12 (subalgebraMatrix_13 o) (subalgebraSelGrp o) (idealSpanIdealIdentity o) (idealSpan_20 o) (submoduleSubmoduleSubalgebra_28 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_173 o)
theorem submoduleSubmoduleSubalgebra_17 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_11 :=
  PureShimura.PadicFrobenius.submoduleInProof_18.natIdealIdentity_3 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_194 o) (idealSpanIdealIdentity o) (selGrpSubalgebraMatrix_2 o)
theorem selGrpSubalgebraMatrix (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_18 :=
  PureShimura.PadicFrobenius.A.selGrp_10 (subalgebraMatrix_13 o) (yUCondition o)
theorem submoduleSubmoduleSubalgebra_31 (_o : AllData) : PureShimura.PadicFrobenius.SubalgebraMvPolynomialCondition :=
  PureShimura.PadicFrobenius.hInlGt.leRflUnit_2
theorem submoduleSubmoduleSubalgebra_22 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_48 :=
  PureShimura.PadicFrobenius.X.matrixSubringNatMap_6 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (idealSpanIdealIdentity o) (submoduleSubmoduleSubalgebra_31 o) (selGrpSubalgebraMatrix_2 o) (submoduleSubmoduleSubalgebra_17 o)
theorem submoduleSubmoduleSubalgebra_3 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_33 :=
  (PureShimura.PadicEtaleCharts.zModProveClosedDistanceConstraints (idealSpanIdealIdentity o) (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (submoduleSubmoduleSubalgebra_34 o) (allDataDualNumber o) (pairConditionAllData o) (dualNumberAllData o) (allData_14 o) (submoduleSubmoduleSubalgebra_15 o) (submoduleSubmoduleSubalgebra_28 o) (subalgebraMatrix_13 o) (monoSubalgebra o) (matrixInProof_401 o) (subalgebraSubmoduleCompletion_4 o) (subalgebraSubmoduleCompletion_2 o) (subalgebraInProof_196 o) (subalgebraInProof_197 o) (subalgebraInProof_194 o) (subalgebraInProof_205 o) (subalgebraInProof_216 o) (subalgebraInProof_175 o) (subalgebraInProof_117 o) (powerSeriesCoefficientNorm o) (subgroupTopSubalgebra o) (subgroupTopLogBound o)).2
theorem submoduleSubmoduleSubalgebra_11 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_32 :=
  PureShimura.PadicFrobenius.AutNatTheory.idealIdentityNatMap (submoduleInProof_522 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (allData_10 o)
theorem matrixSubringSubmodule_2 (_o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_82 :=
  PureShimura.PadicFrobenius.FrobeniusMatrices.redColIdentity
theorem matrixSubringSubmodule_3 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialSubringCondition_6 :=
  PureShimura.PadicFrobenius.hInlGt.matrixSubring_14 (dualNumberAllData o) (matrixSubringSubmodule_2 o) (submoduleSubmoduleSubalgebra_29 o)
theorem submoduleSubmoduleSubalgebra_26 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_34 :=
  PureShimura.PadicFrobenius.AutNatTheory.matrixSubringNatMap_3 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (idealSpanIdealIdentity o) (pairConditionAllData o) (submoduleSubmoduleSubalgebra_34 o) (submoduleSubmoduleSubalgebra_3 o) (submoduleSubmoduleSubalgebra_11 o) (allData_10 o) (matrixSubringSubmodule_3 o) (submoduleSubmoduleSubalgebra_31 o) (subalgebraInProof_194 o) (submoduleSubmoduleSubalgebra_17 o) (idealSpan_20 o) (submoduleSubmoduleSubalgebra_15 o)
theorem submoduleSubmoduleSubalgebra_24 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_50 :=
  PureShimura.PadicFrobenius.X.matrixSubringNat_3 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (idealSpanIdealIdentity o) (pairConditionAllData o) (submoduleSubmoduleSubalgebra_34 o) (submoduleSubmoduleSubalgebra_3 o) (submoduleSubmoduleSubalgebra_11 o) (allData_10 o) (matrixSubringSubmodule_3 o) (submoduleSubmoduleSubalgebra_26 o) (submoduleSubmoduleSubalgebra_17 o) (submoduleSubmoduleSubalgebra_31 o) (subalgebraInProof_194 o) (subalgebraInProof_117 o) (subalgebraSubmoduleCompletion_4 o) (subalgebraSubmoduleCompletion_2 o)
theorem submoduleSubmoduleSubalgebra_20 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_62 :=
  PureShimura.PadicFrobenius.R2Impl.onePosLift_2 (pairConditionAllData o)
theorem submoduleSubmoduleSubalgebra_13 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_53 :=
  PureShimura.PadicFrobenius.AutNatTheory.matrixSubringNatMap_7 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (idealSpanIdealIdentity o) (pairConditionAllData o) (submoduleSubmoduleSubalgebra_34 o) (normIdentityAllData o) (submoduleSubmoduleSubalgebra_20 o)
theorem selNatSubmodule (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_78 :=
  PureShimura.PadicFrobenius.Y.selNat_2 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_194 o) (idealSpanIdealIdentity o) (selGrpSubalgebraMatrix_2 o)
theorem submoduleSubmoduleSubalgebra_21 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_57 :=
  PureShimura.PadicFrobenius.AutNatTheory.matrixSubringNatMap (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (idealSpanIdealIdentity o) (pairConditionAllData o) (submoduleSubmoduleSubalgebra_34 o) (normIdentityAllData o) (submoduleSubmoduleSubalgebra_17 o) (selNatSubmodule o)
theorem submoduleSubmoduleSubalgebra_9 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_51 :=
  PureShimura.PadicFrobenius.X.matrixSubringNatMap_5 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (idealSpanIdealIdentity o) (pairConditionAllData o) (submoduleSubmoduleSubalgebra_34 o) (submoduleSubmoduleSubalgebra_3 o) (submoduleSubmoduleSubalgebra_11 o) (allData_10 o) (matrixSubringSubmodule_3 o) (submoduleSubmoduleSubalgebra_26 o) (selGrpSubalgebraMatrix_2 o) (submoduleSubmoduleSubalgebra_17 o) (subalgebraMatrix_13 o)
theorem selSubmoduleYUCondition (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_75 :=
  PureShimura.PadicFrobenius.Y.selSubmodule_2 (yUCondition o) (subgroupZModSubmodule o) (idealSpanIdealIdentity o) (pairConditionAllData o) (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraMatrix_13 o) (selGrpSubalgebraMatrix o)
theorem submoduleSubmoduleSubalgebra_18 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_45 :=
  PureShimura.PadicFrobenius.X.matrixSubringNat_2 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (idealSpanIdealIdentity o)
theorem submoduleSubmoduleSubalgebra_25 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_52 :=
  PureShimura.PadicFrobenius.X.matrixSubringNatMap_4 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (idealSpanIdealIdentity o) (pairConditionAllData o) (submoduleSubmoduleSubalgebra_34 o) (submoduleSubmoduleSubalgebra_3 o) (submoduleSubmoduleSubalgebra_11 o) (allData_10 o) (matrixSubringSubmodule_3 o) (submoduleSubmoduleSubalgebra_26 o)
theorem submoduleSubmoduleSubalgebra_4 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_79 :=
  PureShimura.PadicFrobenius.Y.selDen_2 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_194 o) (idealSpanIdealIdentity o) (selGrpSubalgebraMatrix_2 o) (pairConditionAllData o) (submoduleSubmoduleSubalgebra_34 o) (allDataDualNumber o) (dualNumberAllData o) (subalgebraSelGrp_2 o) (matrixSubringSubmodule_3 o) (allData_10 o) (matrixInProof_401 o) (submoduleSubmoduleSubalgebra_18 o) (monoSubalgebra o) (submoduleSubmoduleSubalgebra_25 o) (submoduleSubmoduleSubalgebra_11 o) (submoduleSubmoduleSubalgebra_21 o) (submoduleSubmoduleSubalgebra_13 o)
theorem submoduleSubmoduleSubalgebra_30 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_43 :=
  PureShimura.PadicFrobenius.AutNatTheory.matrixSubringNatMap_2 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (idealSpanIdealIdentity o) (submoduleSubmoduleSubalgebra_16 o) (allData_14 o) (subalgebraSelGrp_2 o) (submoduleSubmoduleSubalgebra_17 o) (selGrpSubalgebraMatrix o) (submoduleSubmoduleSubalgebra_22 o) (submoduleSubmoduleSubalgebra_24 o) (submoduleSubmoduleSubalgebra_13 o) (submoduleSubmoduleSubalgebra_21 o) (submoduleSubmoduleSubalgebra_9 o) (selSubmoduleYUCondition o) (submoduleSubmoduleSubalgebra_4 o)
theorem subalgebraMatrix_17 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_21 :=
  PureShimura.PadicFrobenius.B.submoduleIffSubmoduleSubgroup (subalgebraInProof_117 o) (subalgebraSubmoduleCompletion_4 o) (subalgebraSubmoduleCompletion_2 o) (matrixInProof_401 o)
theorem subalgebraSubalgebraMatrix_3 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_100 :=
  PureShimura.PadicFrobenius.selSubfieldNat (idealSpanIdealIdentity o) (submoduleSubmoduleSubalgebra_28 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_196 o) (subalgebraMatrix_13 o) (submoduleSubmoduleSubalgebra_17 o)
theorem selGrpSubalgebraMatrix_5 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_20 :=
  PureShimura.PadicFrobenius.selGrp_9 (subalgebraMatrix_13 o) (selGrpSubalgebraMatrix_2 o) (submoduleSubmoduleSubalgebra_17 o) (selGrpSubalgebraMatrix o) (matrixInProof_401 o)
theorem subalgebraMatrix_15 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_151 :=
  PureShimura.PadicFrobenius.matrixSubringSubmodule (idealSpanIdealIdentity o)
theorem subalgebraMatrix_20 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_37 :=
  PureShimura.PadicFrobenius.B.redSelGrp_2 (subalgebraInProof_117 o) (subalgebraSubmoduleCompletion_4 o) (subalgebraSubmoduleCompletion_2 o) (matrixInProof_401 o) (selGrpSubalgebraMatrix_2 o) (selGrpSubalgebraMatrix o)
theorem selParaSubalgebraMatrix (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_96 :=
  PureShimura.PadicFrobenius.selPara_2 (subalgebraMatrix_15 o) (submoduleSubmoduleSubalgebra_30 o) (subalgebraMatrix_13 o) (selGrpSubalgebraMatrix_2 o) (submoduleSubmoduleSubalgebra_17 o) (selGrpSubalgebraMatrix o) (selGrpSubalgebraMatrix_5 o) (subalgebraMatrix_20 o)
theorem subalgebraMatrix_19 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_86 :=
  PureShimura.PadicFrobenius.B.matrixSubringRed (subalgebraInProof_117 o) (subalgebraSubmoduleCompletion_4 o) (subalgebraSubmoduleCompletion_2 o) (matrixInProof_401 o) (selGrpSubalgebraMatrix_2 o) (selGrpSubalgebraMatrix o)
theorem selGrpSubalgebraMatrix_7 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_94 :=
  PureShimura.PadicFrobenius.selGrp_11 (subalgebraMatrix_13 o) (subalgebraMatrix_17 o) (selGrpSubalgebraMatrix_2 o) (selGrpSubalgebraMatrix_5 o) (subalgebraMatrix_19 o)
theorem selGrpSubalgebraMatrix_4 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_93 :=
  PureShimura.PadicFrobenius.selGrp_4 (subalgebraMatrix_13 o) (subalgebraMatrix_17 o) (selGrpSubalgebraMatrix_2 o) (selGrpSubalgebraMatrix_5 o) (subalgebraMatrix_20 o) (selGrpSubalgebraMatrix_7 o) (subgroupZModFullCondition o) (subgroupZModSubmodule o) (fullConditionOneBound o) (oneBoundSubalgebraMatrix o) (subalgebraInProof_55 o)
theorem subalgebraInProof_259 (_o : AllData) : PureShimura.ChevalleyGroups.MvPolynomialTopCondition_138 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt (subalgebraInProof_166 ‹_›) (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).ssImpl
theorem subalgebraMatrixSubring (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_112 :=
  PureShimura.NumberFieldLamCondition.succPosElimBound (subalgebraInProof_259 o) (idealSpanIdealIdentity o)
theorem subalgebraMatrixSubring_2 (_o : AllData) : PureShimura.PadicFrobenius.ToSubringCondition :=
  PureShimura.ChevalleyGroups.TwoValMulTheory.matrixSubring_2
theorem subalgebraFactorialTor_2 (_o : AllData) : PureShimura.PadicFrobenius.SubalgebraMvPolynomialCondition_4 :=
  PureShimura.ChevalleyGroups.TwoValMulTheory.mvPolynomialTop_4
theorem subalgebraFactorialTor (_o : AllData) : PureShimura.PadicFrobenius.SubmoduleMatrixCondition_19 :=
  PureShimura.ChevalleyGroups.TwoValMulTheory.factorialTor
theorem subalgebraSubalgebraCondition (_o : AllData) : PureShimura.PadicFrobenius.SubalgebraMvPolynomialCondition_3 :=
  PureShimura.ChevalleyGroups.TwoValMulTheory.matrixSubringInstMax
theorem subalgebraCondition_8 (_o : AllData) : PureShimura.PadicFrobenius.SubalgebraCondition_8 :=
  PureShimura.ChevalleyGroups.TwoValMulTheory.mulMemTop_2
theorem subalgebraInProof_199 (_o : AllData) : PureShimura.ChevalleyGroups.MvPolynomialTopCondition_167 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt (subalgebraInProof_139 ‹_›) (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).powDvdIdeal
theorem subalgebraConditionSubalgebra (o : AllData) : PureShimura.PadicFrobenius.SubalgebraMvPolynomialCondition_7 :=
  subalgebraCondition_8 o (subalgebraInProof_205 o) (subalgebraInProof_199 o)
theorem submoduleSubmoduleSubalgebra_14 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_114 :=
  subalgebraMatrixSubring_2 o (subalgebraValuationBound_2 o) (subalgebraFactorialTor_2 o) (subalgebraFactorialTor o) (subalgebraSubalgebraCondition o) (subalgebraConditionSubalgebra o)
theorem submoduleSubmoduleSubalgebra_7 (_o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_118 :=
  PureShimura.PadicFrobenius.MvPowerSeriesSliceCondition.matrixSubringInstMax_2
theorem submoduleSubmoduleSubalgebra_10 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_71 :=
  PureShimura.PadicFrobenius.submoduleInProof_18.natIdealIdentity_6 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_194 o) (idealSpanIdealIdentity o) (selGrpSubalgebraMatrix_2 o) (submoduleSubmoduleSubalgebra_7 o) (submoduleSubmoduleSubalgebra_34 o)
theorem submoduleSubmoduleSubalgebra_6 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_101 :=
  PureShimura.PadicFrobenius.submoduleInProof_18.natIdealIdentity_7 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_194 o) (idealSpanIdealIdentity o) (selGrpSubalgebraMatrix_2 o) (allDataDualNumber o)
theorem selGoodSubalgebraMatrix_2 (_o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_98 :=
  PureShimura.PadicFrobenius.B.threePosMatrixMembership
theorem selGoodSubalgebraMatrix (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_106 :=
  PureShimura.PadicFrobenius.selGood (submoduleSubmoduleSubalgebra_14 o) (subalgebraMatrix_13 o) (selGrpSubalgebraMatrix_2 o) (submoduleSubmoduleSubalgebra_17 o) (selGrpSubalgebraMatrix o) (submoduleSubmoduleSubalgebra_10 o) (submoduleSubmoduleSubalgebra_6 o) (selGoodSubalgebraMatrix_2 o)
theorem selSubalgebraMatrix (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_113 :=
  PureShimura.PadicFrobenius.selInProof_3 (subalgebraMatrix_17 o) (vIdentitySubalgebra o) (subalgebraSubalgebraMatrix_2 o) (subalgebraMatrixAevalIdentity o)
theorem aevalIdentitySubalgebra (o : AllData) : PureShimura.PadicFrobenius.MatrixSubringCondition_17 :=
  PureShimuraBounds.EffectiveWitnesses.endInProof.aevalIdentity_4 (subalgebraInProof_55 o)
theorem subalgebraSubmodule_6 (o : AllData) : PureShimura.PadicFrobenius.MatrixSubringCondition_35 :=
  PureShimura.PadicFrobenius.H.valuationBoundInlInr (subalgebraInProof_62 o) (subalgebraInProof_55 o)
theorem submoduleSubmoduleSubalgebra_19 (o : AllData) : PureShimura.PowerSeriesExpansions.SubgroupZModModelCondition_5 :=
  PureShimura.PowerSeriesExpansions.Q.redColIdentity (submoduleMatrixCanonicalHeights o) (mvPolynomialCanonicalHeights o) (lieHcMin o)
theorem submoduleSubmoduleSubalgebra_23 (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_66 :=
  PureShimura.PowerSeriesExpansions.T.natIdealIdentity_9 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_194 o) (idealSpanIdealIdentity o) (selGrpSubalgebraMatrix_2 o) (subringLieBallEval o)
theorem submoduleSubmoduleSubalgebra_5 (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_155 :=
  PureShimura.PowerSeriesExpansions.T.natIdealIdentity_10 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_194 o) (idealSpanIdealIdentity o) (selGrpSubalgebraMatrix_2 o) (subringLieBallEval o) (allDataDualNumber o)
theorem redPosMvPolynomial (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_165 :=
  PureShimura.PowerSeriesExpansions.Q.redPos (mvPolynomialInProof_48 o)
theorem submoduleSubmoduleSubalgebra_12 (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_135 :=
  PureShimura.PowerSeriesExpansions.T.natIdealIdentity_5 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_194 o) (idealSpanIdealIdentity o) (selGrpSubalgebraMatrix_2 o) (subringLieBallEval o) (uniformPointsSubring o)
theorem submoduleSubmoduleSubalgebra_33 (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_150 :=
  PureShimura.PowerSeriesExpansions.T.uniformPointsNat (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_194 o) (idealSpanIdealIdentity o) (selGrpSubalgebraMatrix_2 o)
theorem subalgebraInProof_188 (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_139 :=
  PureShimura.PowerSeriesExpansions.matrixSubringAbsLe (idealSpanIdealIdentity o)
theorem subalgebraTheore (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_142 :=
  submoduleSubmoduleSubalgebra_33 o (selGrpSubalgebraMatrix_2 o) (submoduleSubmoduleSubalgebra_17 o) (submoduleSubmoduleSubalgebra_28 o) (subringLieBallEval o) (uniformPointsSubring o) (subringSubgroupZMod_2 o) (subalgebraSubringSubmodule_2 o) (subalgebraSubringSubmodule o) (subalgebraInProof_188 o) (subalgebraInProof_161 o) (submoduleSubmoduleSubalgebra_23 o) (submoduleSubmoduleSubalgebra_12 o)
theorem subalgebraSubalgebraTheore (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_177 :=
  redPosMvPolynomial o (selGrpSubalgebraMatrix_2 o) (subringLieBallEval o) (uniformPointsSubring o) (subalgebraInProof_161 o) (submoduleSubmoduleSubalgebra_23 o) (submoduleSubmoduleSubalgebra_12 o) (subalgebraTheore o) (submoduleSubmoduleSubalgebra_5 o)
theorem redPosPosSel (_o : AllData) : PureShimura.PowerSeriesExpansions.PowerSeriesCondition_2 :=
  PureShimura.PowerSeriesExpansions.Q.redPos_2
theorem posSelSubgroupZMod (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_152 :=
  PureShimura.PowerSeriesExpansions.Q.posSel (subgroupZMod_22 o) (subgroupZModTypCondition o) (subgroupZMod_17 o) (subgroupZMod_48 o) (lieCanonicalHeights_2 o)
theorem subalgebraSubalgebraTheore_2 (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_174 :=
  posSelSubgroupZMod o (subringLieBallEval o) (uniformPointsSubring o) (subalgebraInProof_161 o) (submoduleSubmoduleSubalgebra_23 o) (subalgebraTheore o)
theorem submoduleSubalgebraTheore (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_178 :=
  redPosPosSel o (selGrpSubalgebraMatrix_2 o) (subringLieBallEval o) (prodIdentitySubring o) (submoduleSubmoduleSubalgebra_23 o) (submoduleSubmoduleSubalgebra_5 o) (subalgebraSubalgebraTheore o) (subalgebraSubalgebraTheore_2 o)
theorem submoduleSubalgebraFilterEnv (o : AllData) : PureShimura.PadicFrobenius.TopMatrixCondition_2 :=
  submoduleSubmoduleSubalgebra_19 o (selGrpSubalgebraMatrix_2 o) (submoduleSubmoduleSubalgebra_10 o) (submoduleSubmoduleSubalgebra_17 o) (subringLieBallEval o) (ballEvalSubalgebra o) (subalgebraLieTheor o) (lieTheorProdIdentity o) (prodIdentitySubring o) (submoduleSubmoduleSubalgebra_23 o) (submoduleSubmoduleSubalgebra_5 o) (subalgebraSubalgebraTheore o) (submoduleSubalgebraTheore o) (submoduleSubalgebra_2 o)
theorem filterEnvSubalgebraSubmodule (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PadicFrobenius.TopCondition_5 S :=
  ⟨(filterEnv o S), ⟨(subalgebraSubgroupZMod_3 o S), ⟨(subalgebraSubmodule_4 o), ⟨(submoduleSubmoduleSubalgebra_30 o), ⟨(subalgebraMatrix_13 o), ⟨(selGrpSubalgebraMatrix_2 o), ⟨(subalgebraMatrix_17 o), ⟨(subalgebraSubalgebraMatrix_3 o), ⟨(selGrpSubalgebraMatrix_5 o), ⟨(selParaSubalgebraMatrix o), ⟨(selGrpSubalgebraMatrix_4 o), ⟨(subalgebraMatrixSubring o), ⟨(selGoodSubalgebraMatrix o), ⟨(selSubalgebraMatrix o), ⟨(aevalIdentitySubalgebra o), ⟨(vIdentitySubalgebra o), ⟨(subalgebraSubmodule_6 o), ⟨(submoduleSubalgebraFilterEnv o), ⟨(submoduleSubmoduleSubalgebra_17 o), (subgroupZModSubmodule o)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subringSubgroupZMod_4 (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_162 :=
  PureShimura.PowerSeriesExpansions.Q.onePosBase (subringInProof_46 o) (subgroupZMod_20 o)
theorem subalgebraMatrixGrpGrp (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_89 :=
  subringSubgroupZMod_4 o (uniformPointsSubring o) (subalgebraMatrix_7 o)
theorem grpGrpSubalgebraMatrix (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialSubringCondition_17 :=
  PureShimura.PadicFrobenius.hMap_11.grpGrp (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o) (mvPolynomialHcMin o) (hcMinCoefficientNorm o) (subalgebraMatrix_13 o) (selGrpSubalgebraMatrix_2 o) (selGrpSubalgebraMatrix_5 o) (idealSpanIdealIdentity o) (subalgebraMatrix_20 o) (subalgebraMatrix_17 o) PureShimuraBounds.EffectiveWitnesses.filterInProof_5.cn PureShimuraBounds.EffectiveWitnesses.filterInProof_5.ce (matrixInProof_401 o)
theorem envRecSubmodule (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.ToMonoidHomUnderTheory.TopPrimeCondition_4 S :=
  envRecSubalgebra_2 o S (filterEnvSubalgebraSubmodule o S) (subalgebraMatrixGrpGrp o) (grpGrpSubalgebraMatrix o)
theorem envRecSubmodule_2 (_o : AllData) : PureShimura.PadicFrobenius.TopConditionCondition_6 :=
  PureShimura.PadicFrobenius.envRec
theorem submoduleSubmoduleSubalgebra_8 (o : AllData) : PureShimura.PowerSeriesExpansions.SubalgebraCondition_9 :=
  PureShimura.PowerSeriesExpansions.TrdegOverCondition.fibElimBound (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraInProof_194 o)
theorem lieTheorFilter (o : AllData) : PureShimura.PowerSeriesExpansions.SubmoduleMatrixCondition_18 :=
  PureShimura.PowerSeriesExpansions.hMap_17.cardDistinctFinsuppLapply (lieTheor o)
theorem filterCardDistinct (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.MatrixDepGtCondition_2 S :=
  PureShimuraBounds.EffectiveWitnesses.filterInProof_5.cardDistinct S
theorem filterFinsuppLapply (o : AllData) : PureShimura.SpecialClosureComplexity.MatrixSubringCondition_20 :=
  PureShimuraBounds.EffectiveWitnesses.filterInProof_5.finsuppLapply_3
theorem filterInProof_53 (_o : AllData) : PureShimura.PowerSeriesExpansions.MatrixSubringCondition_22 :=
  PureShimuraBounds.EffectiveWitnesses.endInProof.powGtAddGt (allDataReplaceMatrix ‹_›)
theorem filterInProof_50 (_o : AllData) : PureShimura.PowerSeriesExpansions.SubmoduleMatrixCondition_10 :=
  PureShimuraBounds.EffectiveWitnesses.filterInProof_5.mvPowerSeriesDegree
theorem filterInProof_42 (_o : AllData) : PureShimura.PowerSeriesExpansions.SubmoduleMatrixCondition_13 :=
  PureShimuraBounds.EffectiveWitnesses.endInProof.valuationIdentityForAllData (valuationIdentityAllData ‹_›)
theorem filterValuationIdentity_2 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PowerSeriesExpansions.SubgroupTopCondition_6 S :=
  lieTheorFilter o S (filterCardDistinct o S) (filterFinsuppLapply o) (aevalIdentitySubalgebra o) (subringLieBallEval o) (lieTheorProdIdentity o) (subalgebraLieTheor_2 o) (lieTheorSel o) (filterInProof_53 o) (replaceMatrixAllData o) (filterInProof_50 o) (filterInProof_42 o)
theorem valuationIdentityFilter (_o : AllData) : PureShimura.PowerSeriesExpansions.SubmoduleMatrixCondition_14 :=
  PureShimuraBounds.EffectiveWitnesses.endInProof.valuationIdentity_10 (valuationIdentitySubgroupCondition ‹_›)
theorem filterGen (_o : AllData) : PureShimura.PowerSeriesExpansions.MatrixSubringCondition_38 :=
  PureShimuraBounds.EffectiveWitnesses.endInProof.addGtAevalIdentity (subgroupConditionSubalgebra ‹_›)
theorem filterGen_2 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PadicFrobenius.TopLieCondition_2 S :=
  submoduleSubmoduleSubalgebra_8 o S PureShimuraBounds.EffectiveWitnesses.filterInProof_5.gen (subalgebraInProof_197 o) (idealSpanIdealIdentity o) (submoduleSubmoduleSubalgebra_28 o) (subalgebraSubmoduleCompletion_5 o) (selGrpSubalgebraMatrix_2 o) (submoduleSubmoduleSubalgebra_17 o) (selGrpSubalgebraMatrix o) (valuationSubalgebra o) (subalgebraLieTheor_2 o) (selSubgroupZMod o S) (filterValuationIdentity_2 o S) (valuationIdentityFilter o) (filterGen o)
theorem filterSubmodule (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PadicFrobenius.TopLieCondition S :=
  PureShimuraBounds.EffectiveWitnesses.filterInProof_5.hb S
theorem submoduleSubmoduleSubalgebra_27 (_o : AllData) : PureShimura.PowerSeriesExpansions.SubalgebraMatrixCondition_4 :=
  PureShimura.PowerSeriesExpansions.Q.addBoundSel_2
theorem submoduleSubmoduleSubalgebra_2 (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_122 :=
  PureShimura.PowerSeriesExpansions.TrdegOverCondition.natIdealIdentity_4 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_194 o) (idealSpanIdealIdentity o) (selGrpSubalgebraMatrix_2 o) (continuousMatrixSubalgebra o) (subalgebraMatrix_17 o) (selGrpSubalgebraMatrix_5 o) (submoduleSubmoduleSubalgebra_23 o)
theorem grpRatSubmodule (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_159 :=
  PureShimura.PowerSeriesExpansions.TrdegOverCondition.grpRat (submoduleInProof_522 o) (submoduleInProof_609 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_194 o) (idealSpanIdealIdentity o) (selGrpSubalgebraMatrix_2 o) (lieTheorSubring o) (findFindLie o) (lieLieTheor o) (mvPolynomialInProof_164 o)
theorem submoduleSubmoduleSubalgebra (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_132 :=
  PureShimura.PowerSeriesExpansions.T.natIdealIdentity_8 (submoduleInProof_522 o) (submoduleInProof_609 o) (submoduleSubalgebra_5 o) (subalgebraSubmoduleCompletion_5 o) (subalgebraInProof_194 o) (idealSpanIdealIdentity o) (selGrpSubalgebraMatrix_2 o) (subringLieBallEval o)
theorem subalgebraMatrixSubmodule_2 (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_175 :=
  grpRatSubmodule o (subalgebraMatrix_13 o) (selGrpSubalgebraMatrix_5 o) (submoduleSubmoduleSubalgebra_17 o) (submoduleSubalgebra_5 o) (subringLieBallEval o) (lieTheorProdIdentity o) (uniformPointsSubring o) (subalgebraInProof_161 o) (submoduleSubmoduleSubalgebra_23 o) (subalgebraTheore o) (submoduleSubmoduleSubalgebra o) (fConditionSubmoduleSubalgebra o) (selSubgroupZMod_2 o)
theorem subalgebraSubalgebraMatrix_5 (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTopCondition_131 :=
  PureShimura.ChevalleyGroups.matrixSubringReg (idealSpanIdealIdentity o) (subalgebraInProof_175 o)
theorem subalgebraSubalgebraMatrix_4 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_91 :=
  submoduleSubmoduleSubalgebra_27 o (subalgebraInProof_197 o) (submoduleSubmoduleSubalgebra_23 o) (lieTheorSel o) (submoduleSubmoduleSubalgebra_2 o) (subalgebraMatrixSubmodule_2 o) (subalgebraSubalgebraMatrix_5 o)
theorem subalgebraMatrixSubalgebra_2 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_164 :=
  PureShimura.PadicFrobenius.A.selGrp_6 (subalgebraMatrix_13 o) (subalgebraMatrix_17 o) (vIdentitySubalgebra o) (torsionPointsSubalgebra o) (subalgebraSubalgebraMatrix o) (subgroupZModFullCondition o) (subgroupZModSubmodule o) (subalgebraInProof_55 o)
theorem selGrpSubalgebraMatrix_6 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_143 :=
  PureShimura.PadicFrobenius.A.selGrp_8 (subalgebraMatrix_13 o) (subalgebraMatrix_17 o) (subalgebraMatrix_20 o) (selGrpSubalgebraMatrix_5 o) (vIdentitySubalgebra o) (subalgebraInProof_55 o) (hcoordEach_3 o) (forAllData_3 o) PureShimuraBounds.EffectiveWitnesses.filterInProof_5.hd (fun _ => (filterSubalgebra o))
theorem subalgebraGrpGrp (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_127 :=
  PureShimura.PadicFrobenius.B.cardValuationBound (subalgebraInProof_216 o) (subalgebraInProof_55 o)
theorem grpGrpSubalgebraMatrix_2 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialTopCondition_161 :=
  PureShimura.PadicFrobenius.hMap_11.grpGrp_2 (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o) (mvPolynomialHcMin o) (hcMinCoefficientNorm o) (subalgebraMatrix_13 o) (selGrpSubalgebraMatrix_2 o) (selGrpSubalgebraMatrix_5 o) (idealSpanIdealIdentity o) (subalgebraMatrix_20 o) (subalgebraMatrix_17 o) PureShimuraBounds.EffectiveWitnesses.filterInProof_5.cn PureShimuraBounds.EffectiveWitnesses.filterInProof_5.rangeLeStar (matrixInProof_401 o)
theorem filterGenFilterSubmodule (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PadicFrobenius.TopLieCondition_3 S :=
  envRecSubmodule_2 o S (filterEnvSubalgebraSubmodule o S) (filterGen_2 o S) (filterSubmodule o S) (subalgebraSubalgebraMatrix_4 o) (subalgebraMatrixSubalgebra_2 o) (selGrpSubalgebraMatrix_6 o) (subalgebraGrpGrp o) (grpGrpSubalgebraMatrix_2 o)
end PureShimuraProof
