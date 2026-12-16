module
public import P.DiophantineApplications.CrossRatioHeights.IsIntegralIsIntegral
public import P.ArithmeticVariants.EtaleCoordinateSystems.DualLift
public import P.ArithmeticVariants.EtaleCoordinateSystems.DualConstants
public import P.EffectiveLogDerivatives.TangentVectorBounds.SurjectiveIffValuation
public import P.EffectiveLogDerivatives.TangentVectorBounds.LiftCondition2
public import P.EffectiveLogDerivatives.TangentVectorBounds.SizeHeight
public import P.EffectiveLogDerivatives.TangentVectorBounds.MvPolynomial
public import P.EffectiveLogDerivatives.TangentVectorBounds.LiftCondition
public import P.EffectiveLogDerivatives.TangentVectorBounds.HcardCard
public import P.EffectiveLogDerivatives.TangentVectorBounds.LeSelfPow
public import P.EffectiveLogDerivatives.TangentVectorBounds.ValuationConditionIndep
public import P.EffectiveLogDerivatives.TangentVectorBounds.AddBoundInr
public import P.EffectiveLogDerivatives.TangentVectorBounds.MatrixDet

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.QuotFramesTheory
open Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix

structure BirationalData : Prop where
  minpoly : NumberFieldMinpolyCondition
  towerImpl : DualConditionLiftCondition
  expansionInProof_2 : DualConditionLiftCondition_2
  pole : LiftCondition_43
  sum : LiftCondition_116
  towerConstantsLamIdentity : AbcStatementTowerCondition
  liftCondition_34 : LiftCondition_66
  frames : LiftCondition_115
  quot : LiftCondition_105
  algebraMapIff : LiftDualConditionCondition_5
  field : LiftDualConditionCondition_6
  expansionInProof_3 : LiftDualConditionCondition_4
  impArithmeticGt : DualConditionCondition_5

theorem filterInProof_2 : BirationalData where
  minpoly := isIntegralIsIntegral
  towerImpl := dualLiftInProof
  expansionInProof_2 := dualConstants
  pole := liftCondition_65
  sum := liftCondition_66
  towerConstantsLamIdentity := sizeHeight
  liftCondition_34 := liftCondition_54
  frames := liftCondition_61
  quot := hcardCard
  algebraMapIff := leSelfPow_2
  field := valuationConditionIndep
  expansionInProof_3 := addBoundInr_2
  impArithmeticGt := matrixDet_14

end Arithmetic.Variants.LogDerivativeLemmas.QuotFramesTheory
