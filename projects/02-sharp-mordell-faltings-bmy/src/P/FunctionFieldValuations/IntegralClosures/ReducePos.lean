import P.FunctionFieldValuations.IntegralClosures.Approx
import P.FunctionFieldValuations.GaussValuationExtensions.FiniteDimensionalCharZero
import P.FunctionFieldValuations.GaussValuationExtensions.SubringRingHom
import P.FunctionFieldValuations.IntegralClosures.UnivImage
import P.FunctionFieldValuations.GaussValuationExtensions.UnfoldCoeffIff
import P.FunctionFieldValuations.GaussValuationExtensions.EvalIffPart
import P.FunctionFieldValuations.GaussValuationExtensions.ValueTranscendentalIff
import P.FunctionFieldValuations.GaussValuationExtensions.BasicSmoothHypersurfaces
import P.FunctionFieldValuations.GaussValuationExtensions.Frame
import P.FunctionFieldValuations.IntegralClosures.BasicFin
import P.FunctionFieldValuations.IntegralClosures.BasicDivEqInvMul
import P.FunctionFieldValuations.IntegralClosures.BasicClosure2
import P.FunctionFieldValuations.IntegralClosures.BasicClosure3
import P.FunctionFieldValuations.IntegralClosures.BasicClosure
import P.FunctionFieldValuations.IntegralClosures.BasicFin2
import P.FunctionFieldValuations.IntegralClosures.UnfoldTwo
import P.FunctionFieldValuations.IntegralClosures.ResidueField2
import P.FunctionFieldValuations.IntegralClosures.ImageInsertSections
import P.FunctionFieldValuations.IntegralClosures.LiftEqEval
import P.FunctionFieldValuations.GaussValuationExtensions.PairIdentityIsAlgebraicZero
import P.FunctionFieldValuations.IntegralClosures.OffAevalIff
import P.FunctionFieldValuations.IntegralClosures.Shift
import P.FunctionFieldValuations.GaussValuationExtensions.Triv
import P.FunctionFieldValuations.IntegralClosures.FactorialBoundTwo
import P.FunctionFieldValuations.GaussValuationExtensions.Finish
import P.FunctionFieldValuations.IntegralClosures.MemEqn
import P.FunctionFieldValuations.IntegralClosures.ResidueField
import P.FunctionFieldValuations.IntegralClosures.MonicIdentity2
import P.FunctionFieldValuations.IntegralClosures.Split2
import P.FunctionFieldValuations.IntegralClosures.PowNonnegInd
import P.FunctionFieldValuations.IntegralClosures.ExistsEtaleChart
import P.FunctionFieldValuations.IntegralClosures.AlgebraicClosureToAlgHom
import P.FunctionFieldValuations.IntegralClosures.Clear3
import P.FunctionFieldValuations.ProperModelCharts.ExistsDimDegBound
import P.FunctionFieldValuations.ProperModelCharts.ExistsLift2
import P.FunctionFieldValuations.ProperModelCharts.CharZeroCharZeroOfInjectiveAlgebra
import P.FunctionFieldValuations.ProperModelCharts.Restrict
import P.FunctionFieldValuations.IntegralClosures.PosEtaleCoordinates
import P.FunctionFieldValuations.IntegralClosures.StalkMapGermEqGermAppLE
import P.FunctionFieldValuations.ProperModelCharts.Clear
import P.FunctionFieldValuations.ProperModelCharts.ChartElimMono
import P.FunctionFieldValuations.ProperModelCharts.FiniteRangeExistsNotMem
import P.FunctionFieldValuations.IntegralClosures.ToSubringLe
import P.FunctionFieldValuations.ProperModelCharts.TopTop
import P.FunctionFieldValuations.IntegralClosures.FormallySmoothIdeal
import P.FunctionFieldValuations.LaurentExpansions.Split
import P.FunctionFieldValuations.IntegralClosures.IsAdicCompleteMvPowerSeries
import P.FunctionFieldValuations.UltraproductFunctionFields.SmoothCurve
import P.PointedCurveHeights.FamilyHeightBounds.ReducePos

namespace Arithmetic.FunctionFieldValuations

theorem arithmeticSmoothCurve_16 : ContractData_9 := ⟨⟩

theorem arithmeticSmoothCurve_20 : ContractDataContractData_2 := ⟨arithmeticSmoothCurve_16, rangeInclusionApprox arithmeticSmoothCurve_16⟩

theorem arithmeticSmoothCurve_18 : ContractData_5 := ⟨arithmeticSmoothCurve_20, finiteDimensionalCharZero_2 arithmeticSmoothCurve_20⟩

theorem arithmeticSmoothCurve_14 : SmoothHypersurfacesContractData := ⟨arithmeticSmoothCurve_18, subringRingHom arithmeticSmoothCurve_18⟩

theorem univImage_37 : ContractData_4 := ⟨arithmeticSmoothCurve_14, univImage_11 arithmeticSmoothCurve_14⟩

theorem univImage_28 : UnivEraseContractData := ⟨univImage_37, unfoldCoeffIff univImage_37⟩

theorem univImage_26 : CardBoundContractData := ⟨univImage_28, evalIffPart univImage_28⟩

theorem univImage_23 : BasicContractData := ⟨univImage_26, valueTranscendentalIff univImage_26⟩

theorem univImage_32 : ClosureContractData := ⟨univImage_23, basicSmoothHypersurfaces univImage_23⟩

theorem univImageFrame : FrameFrameContractData := ⟨univImage_32, frameInProof_73 univImage_32⟩

theorem basicFin_26 : LatticeContractData := ⟨univImageFrame, basicFin univImageFrame⟩

theorem basicFin_31 : DeriveContractData := ⟨basicFin_26, basicDivEqInvMul basicFin_26⟩

theorem basicFin_30 : ContractData_6 := ⟨basicFin_31, basicClosure_4 basicFin_31⟩

theorem basicFin_17 : ContractDataContractData_3 := ⟨basicFin_30, basicClosure_3 basicFin_30⟩

theorem basicFin_21 : LocalityContractData := ⟨basicFin_17, basicClosure_2 basicFin_17⟩

theorem basicFin_25 : ConnectedContractData := ⟨basicFin_21, basicFin_2 basicFin_21⟩

theorem basicFin_10 : SectionsContractData := ⟨basicFin_25, unfoldTwo_2 basicFin_25⟩

theorem basicFin_29 : ModelConditionModelConditionData := ⟨basicFin_10, modelCondition_7 basicFin_10⟩

theorem basicFin_20 : ContractData_8 := ⟨basicFin_29, abelianVarietyIff_4 basicFin_29⟩

theorem basicFin_3 : LiftLiftContractData := ⟨basicFin_20, liftEqEval basicFin_20⟩

theorem basicFin_8 : FiniteContractData := ⟨basicFin_3, pairIdentityIsAlgebraicZero basicFin_3⟩

theorem basicFin_6 : ContractData_3 := ⟨basicFin_8, offAevalIff basicFin_8⟩

theorem basicFin_32 : JoinContractData := ⟨basicFin_6, consInductionMemSingleton basicFin_6⟩

theorem basicFin_28 : ContractData := ⟨basicFin_32, submoduleUniv_5 basicFin_32⟩

theorem basicFin_15 : ContractContractData := ⟨basicFin_28, factorialBoundTwo basicFin_28⟩

theorem basicFin_16 : AdjoinIdentityContractData := ⟨basicFin_15, basicHaveI basicFin_15⟩

theorem basicFin_12 : ContractData_2 := ⟨basicFin_16, memEqn basicFin_16⟩

theorem basicFin_14 : ContractDataContractData := ⟨basicFin_12, degreeIdentity_11 basicFin_12⟩

theorem basicFin_7 : SignIdentityContractData := ⟨basicFin_14, monicIdentity_2 basicFin_14⟩

theorem basicFin_13 : GenerateGenerateContractData := ⟨basicFin_7, generateInProof_4 basicFin_7⟩

theorem basicFin_4 : PointRepContractData := ⟨basicFin_13, powNonnegInd basicFin_13⟩

theorem basicFin_24 : CanonicalContractData := ⟨basicFin_4, sumMemSubmodule_3 basicFin_4⟩

theorem basicFin_19 : ContractData_7 := ⟨basicFin_24, algebraicClosureToAlgHom basicFin_24⟩

theorem basicFin_18 : ContractDataAtlasLocContractData := ⟨basicFin_19, valuationSubringRange basicFin_19⟩

theorem basicFin_23 : ProjectiveProjectiveData := ⟨basicFin_18, existsDimDegBound basicFin_18⟩

theorem basicFin_27 : CoordBlowupChartRingProjectiveData := ⟨basicFin_23, univErase_10 basicFin_23⟩

theorem basicFin_5 : ProjectiveData_2 := ⟨basicFin_27, charZeroCharZeroOfInjectiveAlgebra_26 basicFin_27⟩

theorem basicFin_9 : ProjectiveDataProjectiveData := ⟨basicFin_5, specCover basicFin_5⟩

theorem basicFin_11 : ProjectiveData := ⟨basicFin_9, posEtaleCoordinates basicFin_9⟩

theorem basicFin_22 : ProjectiveDataProjectiveData_2 := ⟨basicFin_11, memIteratedPreimage basicFin_11⟩

theorem basicFinReduce : ProjectiveData_3 := ⟨basicFin_22, reduceInProof_3 basicFin_22⟩

theorem arithmeticSmoothCurve_17 : ProjectiveDataProjectiveData_3 := ⟨basicFinReduce, chartElimMono basicFinReduce⟩

theorem arithmeticSmoothCurve_22 : AckGtProjectiveData := ⟨arithmeticSmoothCurve_17, finiteRangeExistsNotMem arithmeticSmoothCurve_17⟩

theorem arithmeticSmoothCurve_21 : SpecialiseProjectiveData := ⟨arithmeticSmoothCurve_22, finCardBound arithmeticSmoothCurve_22⟩

theorem topTop_4 : ReduceProjectiveData := ⟨arithmeticSmoothCurve_21, topTop arithmeticSmoothCurve_21⟩

theorem topTop_5 : SpecIdentityFilterConditionData := ⟨topTop_4, formallySmoothIdeal topTop_4⟩

theorem topTop_2 : DescendProjectiveData := ⟨topTop_5, ofRestrictScalarsFiniteAlgebraic topTop_5⟩

end Arithmetic.FunctionFieldValuations

namespace Arithmetic.SmoothCurve

theorem complete : Complete := FunctionFieldValuations.isAdicCompleteMvPowerSeries_2 FunctionFieldValuations.topTop_2

theorem comparable : Comparable := FunctionFieldValuations.smoothCurve_2 FunctionFieldValuations.topTop_2

theorem psiExists : PsiExists := allDeg_2 complete comparable splittingProperties

theorem psiOfOne : PsiOfOne := reducePos_2 comparable splittingProperties

end Arithmetic.SmoothCurve
