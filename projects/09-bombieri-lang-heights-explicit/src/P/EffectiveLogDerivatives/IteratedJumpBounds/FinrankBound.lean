import P.EffectiveLogDerivatives.IteratedJumpBounds.FinrankBound2
import P.EffectiveVojtaInequality.RestrictionOfScalars.AbcStatementComputableRelativeAbc
import P.EffectiveVojtaInequality.RestrictionOfScalars.BlockSize2
import P.EffectiveVojtaInequality.ModelProximityRelations.BlockSizeAddLeAdd
import P.EffectiveVojtaInequality.UltrafilterFrames.RankOneBracket
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGHsize
import P.EffectiveLogDerivatives.IteratedJumpBounds.InjInfinitePlace
import P.EffectiveLogDerivatives.IteratedJumpBounds.MonoValues
import P.ArithmeticVariants.EtaleCoordinateSystems.MonoExpansion
import P.EffectiveLogDerivatives.IteratedJumpBounds.Closed
import P.EffectiveVojtaInequality.SizedFunctionFields.JumpValuationCondition
import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition15
import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition14
import P.EffectiveLogDerivatives.TangentVectorBounds.BirationalData
import P.EffectiveFunctionFields.PlaceDeterminants.All
import P.EffectiveVojtaInequality.IteratedDerivatives.All

namespace Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory
open Arithmetic.V.EffectiveLogDerivatives

theorem monoHGHsize : MonoValuesLiftExpansionData where
  mono := hGHsize
  values := injInfinitePlace
  lift := TopologicalSpaceENNRealCondition.hdownHliftIdealSpan
  cut := TopologicalSpaceENNRealCondition.hxEval
  chartImpl := TopologicalSpaceENNRealCondition.arithmeticVariants_12
  next := TopologicalSpaceENNRealCondition.liftCondition_64
  kernel := TopologicalSpaceENNRealCondition.aevalHspan_2
  relative := TopologicalSpaceENNRealCondition.hcardCardPosIff_2
  push := TopologicalSpaceENNRealCondition.liftCondition_60
  hcardToFinset := HeightTransferImpl.liftCondition_24
  root := HeightTransferImpl.liftCondition_14
  minpoly := HeightTransferImpl.liftCondition_37
  isAlgebraicAdjoin := HeightTransferImpl.liftCondition_40
  factor := HeightTransferImpl.liftCondition_39
  simple := HeightTransferImpl.liftCondition_56
  extend := HeightTransferImpl.strictValuationCondition
  transfer := HeightTransferImpl.liftCondition_19
  powMemO := HeightTransferImpl.neIffExistsMaxImage
  residueNeEval := HeightTransferImpl.liftCondition_63
  expansion := HeightTransferImpl.liftCondition_58
  pivot := PlaceDeterminants.CardSubmoduleCondition_3.liftCondition_74
  normLeEval := PlaceDeterminants.CardSubmoduleCondition_3.liftCondition_81
  liftCondition_22 := PlaceDeterminants.CardSubmoduleCondition_3.liftCondition_41
  expansionInProof := PlaceDeterminants.CardSubmoduleCondition_3.arithmeticInProof_146
  liftCondition_4 := PlaceDeterminants.CardSubmoduleCondition_3.liftCondition_75
  integralIdentityCoeffIdentity := PlaceDeterminants.CardSubmoduleCondition_3.liftCondition_52
  matrixCard := PlaceDeterminants.CardSubmoduleCondition_3.arithmeticInProof_176
  mvPolynomialInProof_4 := PlaceDeterminants.CardSubmoduleCondition_3.hbasisApplyHlength
  level := PlaceDeterminants.CardSubmoduleCondition_3.arithmeticInProof_170
  dichotomy := PlaceDeterminants.CardSubmoduleCondition_3.shortPrimes
  commuting := IteratedDerivatives.CardSubmoduleCondition_3.expansionVertical
  wronskian := IteratedDerivatives.CardSubmoduleCondition_3.liftCondition_77
  uniformMordellCountSharpEqRoot := IteratedDerivatives.CardSubmoduleCondition_3.liftCondition_69
  liftCondition_79 := IteratedDerivatives.CardSubmoduleCondition_3.liftCondition_73
  degree := IteratedDerivatives.CardSubmoduleCondition_3.liftCondition_67
  pNeEval := IteratedDerivatives.CardSubmoduleCondition_3.liftCondition_51
  liftCondition_70 := IteratedDerivatives.CardSubmoduleCondition_3.liftCondition_80
  rangeMemNonunits := IteratedDerivatives.CardSubmoduleCondition_3.liftCondition_53
  leading := IteratedDerivatives.CardSubmoduleCondition_3.insertRange_4
  order := IteratedDerivatives.CardSubmoduleCondition_3.liftCondition_76
  cardMembership := IteratedDerivatives.CardSubmoduleCondition_3.liftCondition_49
  mulIdentity_31 := IteratedDerivatives.CardSubmoduleCondition_3.dualIndep
  split := IteratedDerivatives.CardSubmoduleCondition_3.verticalDual
  gate := IteratedDerivatives.CardSubmoduleCondition_3.arithmeticInProof_94
  quotient := IteratedDerivatives.CardSubmoduleCondition_3.valuesPoints
  space := IteratedDerivatives.CardSubmoduleCondition_3.liftCondition_47
  towerImpl := mvPolynomialMatrix.dualLiftInProof
  expansionInProof_2 := mvPolynomialMatrix.dualConstants
  sum := mvPolynomialMatrix.liftCondition_66

theorem levelAdjoin : LevelAdjoinHeightExpansionData where
  level := TopologicalSpaceENNRealCondition.liftCondition_55
  adjoin := TopologicalSpaceENNRealCondition.valDual_2
  schemeInProof_4 := PlaceDeterminants.CardSubmoduleCondition_3.liftCondition_23
  height := PlaceDeterminants.CardSubmoduleCondition_3.boundCondition
  mono := PlaceDeterminants.CardSubmoduleCondition_3.arithmeticInProof_96
  step := PlaceDeterminants.CardSubmoduleCondition_3.valuesAdjoin
  integralIdentityCoeffIdentity := monoValues
  free := monoExpansion
  lLeSubring := closedInProof_5
  pole := mvPolynomialMatrix.liftCondition_65
  towerImpl := mvPolynomialMatrix.sizeHeight
  base := TopologicalSpaceENNRealCondition.chartSize
  minpoly := mvPolynomialMatrix.isIntegralIsIntegral
  liftCondition_34 := mvPolynomialMatrix.liftCondition_54
  frames := mvPolynomialMatrix.liftCondition_61
  quot := mvPolynomialMatrix.hcardCard
  algebraMapIff := mvPolynomialMatrix.leSelfPow_2
  field := mvPolynomialMatrix.valuationConditionIndep
  expansionInProof_3 := mvPolynomialMatrix.addBoundInr_2
  impArithmeticGt := mvPolynomialMatrix.matrixDet_14

theorem finrankBound_29 (gate : Arithmetic.V.EffectiveForm.CardConditionCondition_3) : ArithmeticCondition_20 finrankBound_6 :=
  finrankBound_33 locInProof_2 monoHGHsize levelAdjoin Arithmetic.V.EffectiveForm.blockSizeAddLeAdd (jumpValuationCondition gate) constantZeroInProof
    blockSizeInProof

end Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory
