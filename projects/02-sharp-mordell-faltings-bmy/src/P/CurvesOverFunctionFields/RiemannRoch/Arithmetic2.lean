import P.CurvesOverFunctionFields.RiemannRoch.ToNatUnfold
import P.CurvesOverFunctionFields.RiemannRoch.EraseMemErase
import P.CurvesOverFunctionFields.RepartitionDuality.LinearIndependentHcard
import P.CurvesOverFunctionFields.RiemannRoch.HFFIdentity
import P.CurvesOverFunctionFields.RiemannRoch.IsDomainIsDomain
import P.CurvesOverFunctionFields.RiemannRoch.HderivLiftHlengthMap
import P.CurvesOverFunctionFields.RepartitionDuality.DerivationConditionPlaceCondition
import P.CurvesOverFunctionFields.RepartitionDuality.HFComap
import P.CurvesOverFunctionFields.RiemannRoch.AlgebraMapIsField
import P.CurvesOverFunctionFields.RepartitionDuality.AlgebraMapPushN
import P.CurvesOverFunctionFields.RiemannRoch.SubZeroSubSelf
import P.CurvesOverFunctionFields.RepartitionDuality.EqBotIffSubmodule
import P.CurvesOverFunctionFields.RiemannRoch.AlgebraMapIsAlgebraicAlgebraMap2
import P.CurvesOverFunctionFields.RiemannRoch.FormallyEtaleOfIsSeparable
import P.CurvesOverFunctionFields.RiemannRoch.TrivSqZeroExtEval
import P.CurvesOverFunctionFields.RiemannRoch.AlgebraMapDerivation
import P.CurvesOverFunctionFields.RiemannRoch.LamHdiag
import P.CurvesOverFunctionFields.RepartitionDuality.UnfoldPlace
import P.CurvesOverFunctionFields.RiemannRoch.MapZeroHahnSeries
import P.CurvesOverFunctionFields.RiemannRoch.ToFunMapOne
import P.CurvesOverFunctionFields.RepartitionDuality.AlgebraMapFiniteEmpty
import P.CurvesOverFunctionFields.RiemannRoch.CharZeroCharZeroOfInjectiveAlgebra
import P.CurvesOverFunctionFields.RiemannRoch.NotExistsPlace
import P.CurvesOverFunctionFields.RepartitionDuality.HderivLiftFinsupp
import P.CurvesOverFunctionFields.RiemannRoch.HframeFIdentity
import P.CurvesOverFunctionFields.RiemannRoch.HordBoundHadmissible
import P.CurvesOverFunctionFields.RepartitionDuality.AlgebraMapSubEqIffEqAdd
import P.CurvesOverFunctionFields.RiemannRoch.ValuationSubringAlgebraMap
import P.CurvesOverFunctionFields.RepartitionDuality.FinrankIdentity
import P.CurvesOverFunctionFields.RiemannRoch.AlgebraMapTranscendentalAlgebraMap
import P.CurvesOverFunctionFields.RiemannRoch.ExistsOfLtBotLtIffNeBot
import P.CurvesOverFunctionFields.RepartitionDuality.HxdefAlgebraMap
import P.CurvesOverFunctionFields.RepartitionDuality.UnfoldFrame3
import P.CurvesOverFunctionFields.RepartitionDuality.SubmoduleSpanInduction
import P.CurvesOverFunctionFields.RiemannRoch.HchainFiniteDimensional
import P.CurvesOverFunctionFields.RepartitionDuality.DerivationIdentity
import P.CurvesOverFunctionFields.RepartitionDuality.PushNegAlgebraMap
import P.CurvesOverFunctionFields.RiemannRoch.TranscendentalIsAlgClosed
import P.CurvesOverFunctionFields.RiemannRoch.ValuationIdentityNorm
import P.CurvesOverFunctionFields.RiemannRoch.IsDiscreteValuationRingExists
import P.CurvesOverFunctionFields.RiemannRoch.Arithmetic3
import P.CurvesOverFunctionFields.RepartitionDuality.HvFieldSimp
import P.CurvesOverFunctionFields.RiemannRoch.FinrankIntermediateField
import P.CurvesOverFunctionFields.RiemannRoch.FinBasisIntermediateField
import P.CurvesOverFunctionFields.RiemannRoch.Arithmetic
import P.CurvesOverFunctionFields.RiemannRoch.AlgebraMapIsAlgebraicAlgebraMap
import P.CurvesOverFunctionFields.RepartitionDuality.ExistsGreatestOfBddFinrank
import P.CurvesOverFunctionFields.RepartitionDuality.EvalIdentityAevalIff
import P.CurvesOverFunctionFields.RepartitionDuality.RatFuncPinf
import P.CurvesOverFunctionFields.RiemannRoch.IntermediateFieldAdjoin
import P.CurvesOverFunctionFields.RepartitionDuality.LinearEquivFinrankEq
import P.CurvesOverFunctionFields.RiemannRoch.FrameFinrankBound
import P.CurvesOverFunctionFields.RepartitionDuality.UnfoldFrame2
import P.CurvesOverFunctionFields.RepartitionDuality.UnfoldFrame
import P.CurvesOverFunctionFields.RepartitionDuality.HzAlgebraMap
import P.CurvesOverFunctionFields.RepartitionDuality.SubmoduleSubmodulePlaceMap
import P.CurvesOverFunctionFields.RiemannRoch.LamLinearMap
import P.CurvesOverFunctionFields.RiemannRoch.SubZeroUnfold
import P.CurvesOverFunctionFields.RiemannRoch.PlaceNeTop
import P.CurvesOverFunctionFields.RepartitionDuality.HderivLiftPlaceMap
import P.CurvesOverFunctionFields.RiemannRoch.AlgebraMapHx
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityAevalIff
import P.CurvesOverFunctionFields.RiemannRoch.HfgAddIdentity
import P.CurvesOverFunctionFields.RiemannRoch.NontrivialTensorProduct
import P.CurvesOverFunctionFields.RiemannRoch.LinearMapRange
import P.CurvesOverFunctionFields.RiemannRoch.TranscendentalHbackGenusIdentity
import P.CurvesOverFunctionFields.RiemannRoch.Hcong
import P.CurvesOverFunctionFields.RiemannRoch.AlgebraMapPlace
import P.CurvesOverFunctionFields.RiemannRoch.ValuationIdentityNatAbs
import P.CurvesOverFunctionFields.RiemannRoch.LamPlace
import P.CurvesOverFunctionFields.RiemannRoch.RatFuncTranscendentalX
import P.CurvesOverFunctionFields.RepartitionDuality.InlMapZero
import P.CurvesOverFunctionFields.RiemannRoch.FilterValuationIdentity
import P.CurvesOverFunctionFields.RiemannRoch.HstrictIdeal

namespace Arithmetic.FunctionFieldCurves

theorem arithmeticInProof_166 : CardInjectiveSupportMonomialPrimes := by
  have hInertia_22 : AlgebraMapTranscendentalCondition := transcendentalIsAlgClosed
  have hInertia_43 : CharZeroIsAlgebraicCondition_3 := formallyEtaleOfIsSeparable_2
  have hInertia_9 : TranscendentalIntermediateField := trivSqZeroExtEval
  have hInertia_2 : IsAlgClosedCharZeroCondition_24 := ratFuncTranscendentalX
  have hInertia_4 : PlaceIsDiscreteValuationRing := algebraMapIsField hInertia_22
  obtain ⟨hInertia_58, hInertia_51, hInertia_57, hInertia_53, hInertia_54⟩ := isDiscreteValuationRingExists_2 hInertia_4
  have hInertia_29 : PlaceAlgebraMapCondition := algebraMapPlace hInertia_4 hInertia_22 hInertia_58 hInertia_51 hInertia_57 hInertia_53
  have hHstrictIdealIdentity : AlgebraMapPlaceCondition_2 := hstrictIdeal hInertia_4 hInertia_22 hInertia_58 hInertia_53
  have hInertia_46 : InfinitePlaceCondition := algebraMapSubEqIffEqAdd hHstrictIdealIdentity hInertia_58 hInertia_51 hInertia_57 hInertia_53
  have hInertia_19 : PlaceValuationIdentityCondition_13 := placeNeTop hInertia_4 hInertia_58 hInertia_53
  have hInertia_26 : PlaceValuationIdentityCondition_14 := eraseMemErase hInertia_19 hInertia_58 hInertia_51 hInertia_57 hInertia_53
  have hPlaceConditionIdentity_2 : PlaceCondition_5 := valuationIdentityNatAbs hInertia_26 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_54
  have hInertia_3 : PlaceAlgebraMapCondition_4 := filterValuationIdentity hPlaceConditionIdentity_2 hInertia_22 hInertia_58 hInertia_51 hInertia_57 hInertia_53
    hInertia_54 hInertia_29
  have hInertia_21 : PlaceValuationIdentityCondition_6 := algebraMapFiniteEmpty hInertia_3 hInertia_58 hInertia_57
  have hInertia_48 : PlaceAlgebraMapCondition_2 := pushNegAlgebraMap hHstrictIdealIdentity hInertia_58 hInertia_51 hInertia_57 hInertia_53
  have hPlaceConditionIdentity_3 : PlaceCondition_2 := submoduleSpanInduction_8 hInertia_58 hInertia_51 hInertia_57
  obtain ⟨hInertia_59, hInertia_56⟩ := hchainFiniteDimensional hPlaceConditionIdentity_3 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_54 hInertia_29
    hInertia_48
  have hInertia_38 : AlgebraMapFinrankCondition_4 := finBasisIntermediateField hInertia_22 hPlaceConditionIdentity_3 hInertia_59 hInertia_56 hInertia_58 hInertia_51 hInertia_57
    hInertia_53 hInertia_21 hPlaceConditionIdentity_2
  have hInertia_49 : AlgebraMapFiniteDimensionalCondition := finrankIntermediateField_3 hInertia_38 hInertia_3 hInertia_59 hInertia_56 hInertia_22 hInertia_21 hInertia_58
  have hArithmeticConditionIdentity_23 : ArithmeticCondition_127 := algebraMapPushN hInertia_49 hInertia_21 hInertia_58 hInertia_51 hInertia_57 hInertia_53
  have hFinrankConditionIdentity_2 : FinrankCondition_13 := algebraMapIsAlgebraicAlgebraMap_3 hInertia_38 hInertia_49 hArithmeticConditionIdentity_23 hInertia_59 hInertia_56 hPlaceConditionIdentity_3 hInertia_21 hInertia_58
    hInertia_51 hInertia_57 hInertia_53 hPlaceConditionIdentity_2
  have hInertia_34 : FiniteDimensionalSubringCondition_3 := toNatUnfold hPlaceConditionIdentity_2 hInertia_59 hInertia_56 hPlaceConditionIdentity_3 hInertia_58 hInertia_51
    hInertia_57 hInertia_53 hInertia_54 hInertia_29
  have hInertia_8 : FiniteDimensionalSubringCondition_2 := existsGreatestOfBddFinrank hInertia_34 hFinrankConditionIdentity_2 hInertia_59 hInertia_56 hArithmeticConditionIdentity_23 hPlaceConditionIdentity_3 hPlaceConditionIdentity_2 hInertia_58 hInertia_51
    hInertia_57 hInertia_53 hInertia_29 hInertia_54
  have hLamPlaceIdentity : LamPlaceCondition := lamPlace hInertia_8 hInertia_59 hInertia_56 hPlaceConditionIdentity_3 hArithmeticConditionIdentity_23 hInertia_21 hInertia_58
    hInertia_51 hInertia_57 hInertia_53
  obtain ⟨hUnfoldPlace_2, hUnfoldPlace⟩ := unfoldPlace hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_29 hInertia_54
  have hInertia_28 : PlaceValuationIdentityCondition_7 := toFunMapOne_4 hUnfoldPlace_2 hUnfoldPlace hInertia_58 hInertia_51 hInertia_57 hInertia_53
    hInertia_29
  have hInertia_15 : AlgebraMapIntegralClosureCondition := valuationSubringAlgebraMap_5 hInertia_4 hInertia_19 hHstrictIdealIdentity hInertia_58 hInertia_51 hInertia_57 hInertia_53
    hInertia_22
  have hFrameConditionIdentity_2 : FrameCondition_3 := charZeroCharZeroOfInjectiveAlgebra_31 hInertia_22 hInertia_43 hInertia_9
  have hDerivationConditionIdentity_5 : DerivationCondition_4 := algebraMapDerivation_3 hInertia_22 hInertia_43
  have hInertia_36 : PlaceDerivationCondition_3 := algebraMapIsAlgebraicAlgebraMap hInertia_15 hInertia_22 hFrameConditionIdentity_2 hInertia_58 hInertia_51 hInertia_57
    hInertia_53 hInertia_29 hInertia_19
  have hInertia_5 : PlaceDerivationCondition := mapZeroHahnSeries hInertia_36 hUnfoldPlace_2 hUnfoldPlace hInertia_28
    hFrameConditionIdentity_2 hDerivationConditionIdentity_5 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_29
  have hInertia_39 : FrameSupportCondition := hxdefAlgebraMap hInertia_21 hInertia_49 hInertia_5 hInertia_28 hDerivationConditionIdentity_5 hInertia_58 hInertia_51
    hInertia_57 hInertia_53 hInertia_54
  have hUnfoldFrameIdentity_3 : FramePlaceCondition_2 := unfoldFrame_3 hInertia_5 hInertia_28 hDerivationConditionIdentity_5 hInertia_58 hInertia_54 hInertia_39 hFrameConditionIdentity_2
    hInertia_51 hInertia_57 hInertia_53
  have hInertia_6 : FramePlaceCondition_6 := hzAlgebraMap hInertia_28 hUnfoldPlace hUnfoldPlace_2 hInertia_5 hDerivationConditionIdentity_5
    hFrameConditionIdentity_2 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_29
  have hUnfoldFrameIdentity : FramePlaceCondition_7 := unfoldFrame hDerivationConditionIdentity_5
  obtain ⟨hInertia_50, hInertia_55, hInertia_52⟩ := frameFinrankBound hInertia_28 hUnfoldPlace_2 hUnfoldPlace hInertia_6
    hUnfoldFrameIdentity_3 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_29 hInertia_54
  have hUnfoldFrameIdentity_2 : FramePlaceCondition_8 := unfoldFrame_2 hInertia_28 hUnfoldPlace_2 hInertia_5 hInertia_6 hDerivationConditionIdentity_5 hInertia_58
    hInertia_54 hInertia_51 hInertia_57 hInertia_53
  have hInertia_35 : SubmoduleFiniteDimensionalCondition_2 := linearMapRange
  have hInertia_40 : SubmoduleFiniteDimensionalCondition_3 := hfgAddIdentity hInertia_35
  have hInertia_14 : FramePlaceCondition_11 := valuationIdentityAevalIff_2 hInertia_35 hInertia_28 hUnfoldPlace_2 hUnfoldPlace hInertia_5
    hDerivationConditionIdentity_5 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_29 hInertia_54
  have hInertia_45 : FramePlaceCondition_4 := submoduleSubmodulePlaceMap hInertia_21 hInertia_40 hInertia_14 hInertia_35 hInertia_8 hInertia_48 hPlaceConditionIdentity_3
    hInertia_59 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_54 hPlaceConditionIdentity_2 hUnfoldFrameIdentity
  have hInertia_12 : FrameLamCondition_2 := lamLinearMap hInertia_45 hInertia_50 hInertia_55 hInertia_39 hUnfoldFrameIdentity_3 hInertia_58 hInertia_51
    hInertia_57 hInertia_53
  have hLamHdiagIdentity : AddSubgroupRangeConditionCondition := lamHdiag hLamPlaceIdentity hInertia_12 hInertia_8 hInertia_50 hInertia_55 hInertia_52 hUnfoldFrameIdentity_3
    hPlaceConditionIdentity_3 hPlaceConditionIdentity_2 hUnfoldPlace_2 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_54 hInertia_29
  have hFinrankIdentityIdentity_2 : FrameFinrankSubringCondition := finrankIdentity_40 hLamHdiagIdentity hInertia_8 hInertia_12 hPlaceConditionIdentity_3 hInertia_59 hInertia_50
    hInertia_55 hInertia_52 hUnfoldFrameIdentity_3 hPlaceConditionIdentity_2 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_54
  have hInertia_42 : FrameFinrankCondition_2 := linearEquivFinrankEq hFrameConditionIdentity_2 hDerivationConditionIdentity_5 hUnfoldFrameIdentity_3 hPlaceConditionIdentity_3 hInertia_39 hInertia_5
    hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_54
  have hInertia_33 : FrameFinrankCondition := subZeroUnfold hInertia_8 hFinrankIdentityIdentity_2 hInertia_42 hInertia_48 hPlaceConditionIdentity_3
    hInertia_59 hInertia_57
  have hInertia_20 : FrameGenusCondition_3 := subZeroSubSelf hInertia_33 hInertia_48 hPlaceConditionIdentity_3 hInertia_59 hInertia_57
  have hArithmeticConditionIdentity_31 : ArithmeticCondition_190 := eqBotIffSubmodule hArithmeticConditionIdentity_23 hInertia_21 hPlaceConditionIdentity_3 hInertia_58
  obtain ⟨hDerivationIdentity_24, hDerivationIdentity_23, hDerivationIdentity_22⟩ := derivationIdentity_71 hInertia_33 hInertia_20 hArithmeticConditionIdentity_31 hInertia_59 hInertia_56 hPlaceConditionIdentity_3
    hArithmeticConditionIdentity_23 hInertia_21 hInertia_58 hFrameConditionIdentity_2 hInertia_46
  have hPlaceConditionIdentity_4 : PlaceCondition_6 := hderivLiftPlaceMap hInertia_21 hInertia_33 hDerivationIdentity_24 hPlaceConditionIdentity_2 hPlaceConditionIdentity_3
    hArithmeticConditionIdentity_31 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hFrameConditionIdentity_2
  have hInertia_47 : PlaceGenusCondition_4 := hderivLiftFinsupp hInertia_33 hInertia_20 hDerivationIdentity_24 hInertia_49 hPlaceConditionIdentity_3 hArithmeticConditionIdentity_23 hInertia_21 hInertia_58
    hFrameConditionIdentity_2 hInertia_51 hInertia_57 hInertia_53
  have hInertia_23 : EtaleCoordinatesFrameCurParData := hvFieldSimp hPlaceConditionIdentity_3 hInertia_58 hInertia_51 hInertia_57 hInertia_53
  have hInertia_31 : PlaceValuationIdentityCondition_12 := arithmeticInProof_227 hInertia_23 hInertia_33 hDerivationIdentity_24 hArithmeticConditionIdentity_31 hPlaceConditionIdentity_3 hInertia_59 hInertia_58
    hFrameConditionIdentity_2
  have hInertia_27 : IsAlgClosedCharZeroCondition_18 := inlMapZero_2 hInertia_2 hInertia_4 hInertia_58 hInertia_51 hInertia_57 hInertia_53
  have hInertia_25 : IsAlgClosedCharZeroCondition_16 := ratFuncPinf hInertia_2 hInertia_27 hInertia_20 hUnfoldFrameIdentity_3 hInertia_58 hInertia_51 hInertia_57 hInertia_53
    hInertia_54 hFrameConditionIdentity_2
  have hInertia_24 : FiniteDimensionalCondition_2 := algebraMapTranscendentalAlgebraMap hInertia_22
  have hInertia_44 : IntermediateFieldFiniteDimensional_13 := existsOfLtBotLtIffNeBot hInertia_22
  have hInertia_7 : FiniteDimensionalPlaceCondition := evalIdentityAevalIff hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_54
  have hInertia_13 : FiniteDimensionalPlaceCondition_2 := algebraMapHx hInertia_7 hInertia_49 hPlaceConditionIdentity_4 hInertia_21 hInertia_48 hHstrictIdealIdentity hInertia_58
    hInertia_51 hInertia_57 hInertia_53
  have hArithmeticIdentity_40 : FiniteDimensionalPlaceCondition_5 := arithmeticInProof_198 hInertia_7 hInertia_13 hPlaceConditionIdentity_3 hInertia_58 hInertia_51 hInertia_57 hInertia_53
    hInertia_54
  have hInertia_10 : FiniteDimensionalPlaceCondition_4 := valuationIdentityNorm hInertia_13 hInertia_7 hInertia_15 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_54
    hInertia_29 hPlaceConditionIdentity_2
  have hInertia_37 : FiniteDimensionalPlaceCondition_3 := linearIndependentHcard hInertia_13 hInertia_7 hInertia_10 hInertia_15 hInertia_29 hInertia_58
    hInertia_51 hInertia_57 hInertia_53 hPlaceConditionIdentity_2
  have hHframeFIdentityIdentity : PairSpaceCondition_2 := hframeFIdentity hInertia_13 hInertia_7 hInertia_20 hUnfoldFrameIdentity_3 hFrameConditionIdentity_2 hInertia_43 hInertia_39
    hInertia_5 hInertia_28 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_54 hInertia_21
  have hInertia_18 : FrameGenusCondition_5 := intermediateFieldAdjoin_27 hInertia_33 hInertia_20 hDerivationIdentity_24 hDerivationIdentity_23 hInertia_44 hInertia_13 hInertia_7
    hHframeFIdentityIdentity hInertia_49 hPlaceConditionIdentity_3 hInertia_21 hInertia_58 hInertia_51 hInertia_57 hInertia_53
  have hInertia_16 : IsDomainTensorProductCondition := nontrivialTensorProduct_2 hInertia_22
  have hInertia_30 : IsAlgClosedCondition_3 := isDomainIsDomain hInertia_22
  have hHFComapIdentity : StmtConditionPlaceCondition := hFComap hInertia_4 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_54
    hInertia_15 hHstrictIdealIdentity hInertia_7
  have hHFFIdentityIdentity : StmtConditionDerivationCondition := hFFIdentity_2 hInertia_43 hInertia_9
  have hInertia_17 : StmtConditionPlaceCondition_2 := derivationConditionPlaceCondition hHFFIdentityIdentity hUnfoldFrameIdentity_3 hDerivationConditionIdentity_5 hInertia_53 hInertia_58 hInertia_51 hInertia_57
    hInertia_54 hInertia_29 hInertia_46 hInertia_39 hUnfoldPlace_2 hInertia_5 hInertia_28 hHFComapIdentity hPlaceConditionIdentity_3 hInertia_59
    hInertia_33 hInertia_20 hDerivationIdentity_24 hInertia_56 hFrameConditionIdentity_2
  have hInertia_32 : StmtConditionGenusCondition := hderivLiftHlengthMap hDerivationIdentity_24 hInertia_46 hInertia_17 hHFFIdentityIdentity
    hHFComapIdentity hUnfoldFrameIdentity_3 hInertia_33 hInertia_39 hFrameConditionIdentity_2
  have hHcongIdentity : PlaceInjectiveIdentityCondition := hcongInProof_2 hInertia_58 hInertia_51 hInertia_57 hInertia_53
  have hGenusConditionIdentity : GenusCondition_8 := transcendentalHbackGenusIdentity hHcongIdentity hInertia_22
  have hInertia_11 : FiniteDimensionalIsGaloisCondition := notExistsPlace hInertia_13 hInertia_7 hPlaceConditionIdentity_2 hHcongIdentity hInertia_10 hInertia_58
    hInertia_51 hInertia_57 hInertia_53
  have hInertia_41 : AlgebraMapFieldRangeCondition := hordBoundHadmissible hInertia_11 hInertia_13 hInertia_7 hHcongIdentity hInertia_28 hUnfoldPlace
    hUnfoldPlace_2 hInertia_58 hInertia_51 hInertia_57 hInertia_53 hInertia_29
  exact
    { unfoldVAdd := hInertia_58
      addValuationWithTop := hInertia_51
      ratFunc := hInertia_57
      placeCondition_2 := hInertia_53
      ratFunc_3 := hInertia_54
      ratFunc_2 := hInertia_29
      ratFunc_4 := hInertia_21
      arithmeticCondition_2 := hArithmeticConditionIdentity_23
      ratFunc_15 := hInertia_48
      ratFunc_8 := hInertia_46
      sumMax := hInertia_49
      frameCondition := hFrameConditionIdentity_2
      derivationCondition := hDerivationConditionIdentity_5
      ratFunc_5 := hInertia_59
      placeCondition := hPlaceConditionIdentity_3
      saturationInProof := hInertia_33
      ratFunc_7 := hInertia_20
      ratFunc_50 := hInertia_25
      ratFunc_40 := hInertia_27
      ratFunc_30 := hInertia_28
      ratFunc_17 := hUnfoldPlace_2
      ratFunc_21 := hUnfoldPlace
      ratFunc_11 := hInertia_5
      ratFunc_43 := hInertia_6
      ratFunc_58 := hUnfoldFrameIdentity
      ratFunc_25 := hInertia_45
      ratFunc_27 := hUnfoldFrameIdentity_2
      dualInProof_7 := hLamHdiagIdentity
      placeCondition_5 := hPlaceConditionIdentity_2
      placeCondition_3 := hPlaceConditionIdentity_4
      ratFunc_26 := hInertia_13
      ratFunc_28 := hInertia_7
      comapDistinctLeAevalIdentity := hHframeFIdentityIdentity
      ratFunc_42 := hInertia_10
      ratFunc_35 := hInertia_37
      ratFunc_54 := hInertia_11
      inertia := hInertia_41
      ratFunc_47 := hInertia_15
      adjoinIdentity := hInertia_23
      ratFunc_37 := hInertia_18
      ratFunc_36 := hInertia_30
      arithmeticInProof_98 := hInertia_16
      ratFunc_49 := hInertia_32
      ratFunc_44 := hHFComapIdentity
      ratFunc_55 := hInertia_17
      ratFunc_45 := hHFFIdentityIdentity
      ratFunc_12 := hHcongIdentity
      genusCondition := hGenusConditionIdentity
      ratFunc_9 := hUnfoldFrameIdentity_3
      ratFunc_31 := hInertia_24
      ratFunc_19 := hInertia_44
      ratFunc_13 := hInertia_50
      ratFunc_16 := hInertia_55
      ratFunc_18 := hInertia_52
      arithmeticCondition_5 := hArithmeticConditionIdentity_31
      ratFunc_10 := hDerivationIdentity_24
      ratFunc_14 := hDerivationIdentity_23
      finrankCondition := hDerivationIdentity_22
      ratFunc_48 := hInertia_47
      ratFunc_56 := hInertia_31
      ratFunc_63 := hArithmeticIdentity_40
      ratFunc_20 := hInertia_43
      ratFunc_38 := hInertia_9 }

end Arithmetic.FunctionFieldCurves
