import P.CurvesOverFunctionFields.HeightDuality.AInter

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves

set_option linter.unusedVariables false

theorem valDual (dualInProof_92 : LiftConditionCondition_21) (dualInProof_100 : LiftConditionCondition_4) (dualInProof_98 : LiftConditionLiftCondition_5) (dualInProof_108 : LiftConditionLiftCondition_6)
    (symplecticGroupInProof_20 : LiftConditionLiftCondition_7) (dualInProof_107 : LiftConditionLiftCondition_4) (dualInProof_89 : ArithmeticLocCondition_3) (stepsInProof : LiftCondition) (dualInProof_102 : LiftGroundConditionCondition)
    (dualInProof_93 : LiftGroundConditionCondition_2) (liftInProof_39 : LiftConeConditionCondition) (dualInProof_106 : GroundConditionLiftCondition) (dualInProof_96 : DerivationConditionCondition) (groundCondition_33 : GroundCondition)
    (dualInProof_77 : ArithmeticConditionCondition_15) (htargetInProof_2 : subringWittVector) (dualInProof_84 : FamQuantitativeCondition_2) (liftCondition_216 : LiftCondition_81) (dualInProof_91 : GroundAvoidsCentersCondition_2) (dualInProof_99 : InjectiveConditionSubmoduleCondition)
    (finrankLog_3 : RegularConditionCondition_2) (dualInProof_83 : CharZeroIdealCondition) (dualInProof_103 : RegularConditionCardCarrierCondition) (dualInProof_88 : RegularConditionCardCarrierCondition_5) (dualInProof_90 : RegularConditionCardCarrierCondition_2)
    (dualInProof_101 : RegularConditionCardCarrierCondition_3) (dualInProof_97 : RegularConditionCardCarrierCondition_4) (regularCondition_11 : RegularCondition_2) (dualInProof_78 : CardCarrierCondition_2) (dualInProof_87 : CardCarrierIndepCondition)
    (dualInProof_95 : CardConditionCondition_7) (dualInProof_85 : GroundLiftCondition) (dualInProof_104 : FilterConditionFullCondition_2) (fullCondition_67 : FullCondition_4) (hRootInProof_7 : GenusConditionCondition_2)
    (dualInProof_82 : FilterConditionFullCondition) (dualInProof_105 : FactorialConditionConsCondition) (dualInProof_109 : FactorialConditionConsCondition_2) (dvdTrans_3 : ConsConditionFactorialCondition) (comonInProof : FactorialConditionConsCondition_3) (dualInProof_94 : InterConditionCenterInvariant_2)
    (interInProof_10 : InterConditionCenterInvariant) (dualInProof_81 : ModelConditionCondition_10) (dualInProof_86 : CenterInvariantCondition_2) (dualInProof_80 : CenterInvariantDualCondition) (dualInProof_79 : BoundedDegreeCondition_6) (dualCondition_7 : DualCondition_4)
    (dualCondition_6 : DualCondition_3) (finrankInProof_22 : DualCutOutInWeightCondition) :
    NormValuationMeanVData → CardInjectiveSupportMonomialPrimes → NodalReduction.IsAlgebraicValuationCondition_2 → Dual := fun interInProof_8 interInProof_11 dualInProof_111 =>
  have hFormConditionIdentity : FormCondition := dualInProof_92
  have hDual_15 : PolyIsHomogeneousCondition := dualInProof_100
  have hDual_25 : MatrixIndepConditionFilterPrimesData := dualInProof_108
  have hDual_8 : SubmoduleMvPolynomialCondition := symplecticGroupInProof_20
  have hDual_13 : EffectiveFormCondition_4 := dualInProof_107 interInProof_8
  have hLiftIdentity_3 : Lift := liftInProof_39
  have hDual_18 : IntermediateFieldAlgebraicCondition_2 := dualInProof_106
  have hDual_17 : RangeBoundTopCondition_4 := groundCondition_33
  have hDual_27 : RealRangeCondition := dualInProof_91
  have hInjectiveConditionIdentity : InjectiveCondition_4 := dualInProof_99
  have hDual_14 : TranscendentalFinrankCondition := dualInProof_90 interInProof_8 interInProof_11
  have hDual_3 : CharZeroIsAlgClosedCondition_69 := dualInProof_101
  have hDual_19 : SubgroupRelIndexCondition_2 := dualInProof_97
  have hDual_26 : ValuationSubringFintyCondition := regularCondition_11
  have hFilterConditionIdentity_3 : FilterCondition_2 := dualInProof_104
  have hFactorialConditionIdentity : FactorialCondition_23 := dualInProof_105
  have hFactorialConditionIdentity_2 : FactorialCondition_18 := dualInProof_109
  have hConsConditionIdentity : ConsCondition := dvdTrans_3
  have hInterConditionIdentity : InterCondition_13 := dualInProof_94
  have hDual_4 : MvPolynomialSpaceCondition := dualInProof_81
  have hDual_11 : AlgebraicIndependentCondition_2 := dualInProof_98 dualInProof_111 hDual_15
  have hDual_12 : RangeBoundTopCondition_2 := dualInProof_89 hDual_15
  have hDual_23 : AppSubMatrixDistribSMulData := dualInProof_96 hDual_18
  have hArithmeticConditionIdentity_5 : ArithmeticCondition_19 := dualInProof_77 hLiftIdentity_3
  have hDual_6 : EquivPermCondition_2 := liftCondition_216 hLiftIdentity_3
  have hSubmoduleConditionIdentity_14 : SubmoduleCondition := finrankLog_3 hDual_8 hDual_27 hInjectiveConditionIdentity
  have hDual_2 : CharZeroIntermediateFieldCondition := dualInProof_83 dualInProof_111 hFormConditionIdentity
  have hDual_9 : AlgebraicIndependentAdjoinCondition_4 := dualInProof_103 hDual_18
  have hCardCarrierIdentity : CardCarrier := dualInProof_78 hDual_3 hDual_19 hDual_26
  have hFullIdentity_2 : FullImpl := fullCondition_67 hFormConditionIdentity
  have hIterateClassIdentity : IterateClass := hRootInProof_7 hFormConditionIdentity
  have hDual : CardSubmoduleCondition := comonInProof hDual_25 hFactorialConditionIdentity hFactorialConditionIdentity_2 hConsConditionIdentity
  have hInter_2 : InterPairCondition := interInProof_10 hInterConditionIdentity
  have hDual_7 : ColIdentityBallData := dualInProof_86 hDual_4
  have hDual_28 : MatrixTranslateIsSymmPhaseCases := stepsInProof hDual_12
  have hDual_20 : ArithmeticCondition_244 := dualInProof_93 hDual_11
  have hDual_29 : LeadInlCarrier := htargetInProof_2 hDual_18 hDual_17 hArithmeticConditionIdentity_5
  have hDual_16 : ValuationAlgebraicIndependent := dualInProof_88 hDual_2 hDual_9
  have hDual_32 : IdealInrBoundCondition_2 := dualInProof_87 hDual_14 hCardCarrierIdentity
  have hDual_30 : IsClosedIsOpenCondition := dualInProof_82 hFormConditionIdentity hDual_11 hDual_25 hFilterConditionIdentity_3 hFullIdentity_2 hIterateClassIdentity
  have hCenterInvariantIdentity : CenterInvariant := dualInProof_80 hDual_7
  have hDual_24 : ArithmeticCondition_315 := dualInProof_102 hDual_28
  have hIndepIdentity_140 : Indep := dualInProof_84 hDual_23 hDual_17 hDual_29
  have hDual_21 : SubalgebraValuationSubringCondition := dualInProof_79 hCenterInvariantIdentity
  have hDual_31 : NumberFieldMvPolynomialCondition_9 := dualInProof_95 hIndepIdentity_140 hDual_16 hDual_32
  have hDual_5 : DegSubSummableDegData := dualInProof_85 hDual_24 hDual_20 hLiftIdentity_3 hIndepIdentity_140 hDual_6 hSubmoduleConditionIdentity_14 hDual_31
  have hDual_22 : CharZeroIsAlgClosedCondition_9 := dualCondition_7 hDual_25 hDual_8 hDual_13 hDual_5 hDual_30 hDual hInter_2
  have hDual_10 : ValuationBoundUltrafilterCarrier := dualCondition_6 hFormConditionIdentity hDual_25 hDual_8 hDual_13 hDual_23 hDual_21 hDual_22
  have hDualIdentity_7 : Dual := finrankInProof_22 hFormConditionIdentity hDual_10
  hDualIdentity_7

end Arithmetic.ModuliHeights.HeightDuality
