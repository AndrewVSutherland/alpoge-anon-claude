import P.CanonicalClassInequality.LatticeChernInequality.Count

namespace Arithmetic.Parshin.LatticeChernInequality

theorem valDual
    (topInProof_128 : FinrankConditionCutOutInWeight) (topInProof_79 : FamIndepCondition_2) (topInProof_78 : ArithmeticValuationCondition_2) (topInProof_76 : BaseSubCondition_2) (topInProof_105 : BaseSubCondition_3) (topInProof_94 : BaseSubCondition)
    (topInProof_73 : BaseSubCondition_5) (hVInProof : ValuationConditionCondition_2) (topInProof_106 : BaseSubCondition_4) (topInProof_99 : SubFramesCondition) (topInProof_98 : ArithmeticConditionCondition_4)
    (topInProof_71 : ArithmeticAllDegreesFormCondition_2) (topInProof_120 : SubFramesCondition_2) (topInProof_85 : TowerConditionTowerCondition) (arithmeticCondition_179 : ArithmeticCondition_124) (topInProof_70 : MatrixFderivPositivityCondition)
    (topInProof_87 : CardConditionFramesCondition) (topInProof_127 : FramesBaseCondition) (topInProof_88 : GroundAvoidsCentersCondition_3) (topInProof_72 : CardConditionSchemeSettingCondition) (hVInProof_4 : ArithmeticAbelianHeightsCondition_5)
    (topInProof_133 : ArithmeticAllDegreesFormCondition_29) (topInProof_125 : BaseLocalCondition_2) (topInProof_100 : AbcStatementRelativeInequalityAt) (topInProof_84 : BaseSubringCondition) (topInProof_103 : ArithmeticCondition_134) (topInProof_132 : BaseValuationConditionCondition)
    (topInProof_117 : LiftEtaleCoordinatesCondition_2) (topInProof_107 : ValIsCMConditionCondition) (topInProof_104 : GroundAvoidsCentersCondition) (topInProof_134 : CardCarrierCondition) (topInProof_75 : BaseSubringCondition_2)
    (topInProof_124 : ValuationConditionJumpCondition_2) (topInProof_89 : BaseLocalCondition_4) (topInProof_111 : BaseLocalCondition_5) (topInProof_92 : BoundedDegreeCondition_6) (topInProof_122 : BaseLocalCondition_3)
    (topInProof_113 : BaseLocalCondition) (topInProof_123 : BaseTopCondition_3) (topInProof_121 : BaseTopCondition_2) (topInProof_108 : BaseTopCondition) (topInProof_74 : ConeTangentCondition)
    (topInProof_126 : LiftConeConditionCondition) (topInProof_110 : BaseLiftCondition_2) (topInProof_86 : LiftConeConditionCondition_2) (topInProof_95 : FilterConditionCondition) (topInProof_131 : CardConditionCondition_28)
    (topInProof_93 : ContainsSpecialLinearCondition_6) (topInProof_97 : ContainsSpecialLinearSubCondition_5) (topInProof_118 : SubMatrixCondition_3) (topInProof_77 : GeneratorsConditionCondition) (topInProof_109 : MatrixBaseCondition_3)
    (topInProof_82 : ArithmeticCondition_58) (topInProof_129 : MatrixBaseCondition_2) (topInProof_102 : MatrixBaseCondition) (topInProof_81 : BaseFilterConditionCondition)
    (topInProof_101 : FilterConditionCondition_3) (topInProof_91 : CharZeroValuationSubringCondition_6) (topInProof_115 : CardConditionMatrixCondition) (topInProof_112 : MatrixCardConditionCondition) (topInProof_119 : LiftCountCondition)
    (topInProof_114 : CountMatrixCondition) (topInProof_83 : MatrixContainsSpecialLinearCondition_5) (topInProof_116 : ContainsSpecialLinearCondition_12) (topInProof_130 : ArithmeticCondition_240) (topInProof_80 : ArithmeticCondition_291)
    (topInProof_90 : ArithmeticCondition_206) (topInProof_96 : ArithmeticCondition_271) :
    SchemeBranchSmoothCurveIntegralData → ModelConditionCondition_5 → BasisSubmoduleCondition ∧ BasisBoundConditionCondition := fun k topInProof_138 => by
  have baseInProof_25 : Base := ⟨k.aevalEqAlgebraMap, k.spanRange_3⟩
  have interInProof_2 : NumberFieldFinitePlaceSetupData := topInProof_78 baseInProof_25
  have hGaugeIdentity : ProjectiveVarietiesCondition_2 := topInProof_128 baseInProof_25 interInProof_2
  have hInter : SubTranscendentalCondition := topInProof_79 baseInProof_25 hGaugeIdentity
  have hTopInProof_8 : SubmoduleFinrankCondition_7 := topInProof_76 baseInProof_25
  have hTopInProof_11 : LinearOrderSubmoduleCondition := topInProof_105 baseInProof_25
  have hTopInProof_38 : ArithmeticConditionCondition_66 := topInProof_94 baseInProof_25
  have hTopInProof_33 : ValuationSubringAlgebraMapCondition_14 := topInProof_73 baseInProof_25
  have coeffMem : MvPolynomialTotalDegreeCondition_8 := hVInProof baseInProof_25
  have hTopInProof_40 : ValuationSubringSubmoduleCondition := topInProof_106 baseInProof_25 hTopInProof_38 hTopInProof_33
  have hTopInProof_35 : AddSubmonoidEvalCondition := topInProof_99
  have hRootInProof_3 : ArithmeticCondition := topInProof_98
  have hSub : Sub := topInProof_71
  have hTopInProof_19 : SubmoduleSpanCondition_35 := topInProof_120 hSub
  have posLogInProof_3 : FramesImpl := topInProof_85
  have hTopInProof_41 : BelowFinsuppCondition := arithmeticCondition_179 posLogInProof_3
  have skelInProof_2 : ImpCongrRightData := topInProof_70 posLogInProof_3
  have hCardConditionIdentity_3 : CardCondition_30 := topInProof_87
  have hTopInProof_14 : BasisOverCondition := topInProof_127
  have hTopInProof_17 : MonomialOrderBasisCondition := topInProof_88 hTopInProof_19 posLogInProof_3
  have skelInProof_9 : FiniteDimensionalSubalgebraCondition := topInProof_72
  have submonoidCondition_6 : UniformlyEncardCondition := hVInProof_4 baseInProof_25
  have hTopInProof_9 : PlaceValuationSubringCondition := topInProof_125 baseInProof_25
  have hVolumeBound : subringInProof_10 := topInProof_84 baseInProof_25
  have ihInProof_3 : ProjectiveVarietiesCondition_8 := topInProof_103 baseInProof_25
  have formHeightImpl : SubfieldWittVectorCondition := topInProof_133 baseInProof_25 submonoidCondition_6 ihInProof_3
  have iSupConstZero_2 : LocalImpl := topInProof_100 baseInProof_25 hTopInProof_33 ihInProof_3 hTopInProof_9
  have filterInProof_55 : ValuationCondition := topInProof_132 baseInProof_25 coeffMem ihInProof_3
  have hTopInProof_10 : ToLinearMapSmulEqZModAddRightData := topInProof_117 baseInProof_25 ihInProof_3 hTopInProof_9 filterInProof_55
  have hTopInProof_16 : PlaceSumIdentityCondition := topInProof_107 baseInProof_25 ihInProof_3
  have germInProof_18 : IdealIsPrimeCondition := topInProof_104 baseInProof_25 hTopInProof_33
  have optionEquivLeftInProof_7 : SubgroupEquivBoxPminData := topInProof_134 baseInProof_25 interInProof_2 hVolumeBound ihInProof_3 iSupConstZero_2 hTopInProof_16 germInProof_18
  have hTopInProof_30 : PlaceLocCondition := topInProof_75 baseInProof_25 interInProof_2 hVolumeBound ihInProof_3 germInProof_18
  have hNatural : FixedDegreeImpl := topInProof_124 baseInProof_25 ihInProof_3 iSupConstZero_2 hTopInProof_10 hTopInProof_30
  have hTopInProof_20 : SubMembershipProdsCondition := topInProof_89 baseInProof_25 hGaugeIdentity ihInProof_3 iSupConstZero_2 germInProof_18 hNatural
  have hTopInProof_4 : ProjectiveVarietiesMeasurableSet := topInProof_111 baseInProof_25 hTopInProof_33 hTopInProof_11 iSupConstZero_2 germInProof_18
  have dualInProof_79 : SubalgebraValuationSubringCondition := topInProof_92 formHeightImpl hTopInProof_8 hTopInProof_4 optionEquivLeftInProof_7
  have hFormHeightIdentity_9 : ArithmeticCondition_557 := topInProof_122 formHeightImpl dualInProof_79
  have hTopInProof_25 : ReadConditionSumCondition := topInProof_113 baseInProof_25 hInter ihInProof_3 iSupConstZero_2 hNatural hFormHeightIdentity_9 optionEquivLeftInProof_7
  have hTopInProof_21 : RootsCondition := topInProof_123 baseInProof_25 ihInProof_3
  have hTopInProof_15 : MonoClosedCondition := topInProof_121 hTopInProof_41
  have hTopInProof_12 : SystemCharZeroCondition := topInProof_108
  have hTop : Top := topInProof_74 baseInProof_25 hGaugeIdentity hTopInProof_15 hTopInProof_12 hTopInProof_4 hTopInProof_20
  have liftInProof_39 : Lift := topInProof_126 formHeightImpl hTopInProof_35 hRootInProof_3 hSub
  have hTopInProof_31 : AlgebraMapCondition_26 := topInProof_110 baseInProof_25 submonoidCondition_6 liftInProof_39
  have hTopInProof_32 : PrimeSubfieldCondition_3 := topInProof_86 baseInProof_25 hTopInProof_40 hTopInProof_35 hTopInProof_31 hTopInProof_21 hTopInProof_15 hTop hFormHeightIdentity_9
  have arithmeticAbelianHeights_28 : DepMatrixCondition := topInProof_95 baseInProof_25 hTopInProof_35 ihInProof_3 iSupConstZero_2 hTopInProof_31 hTopInProof_21 hTopInProof_15 hTop hTopInProof_4 hTopInProof_25
  have hTopInProof_2 : AddSubgroupSubmoduleCondition := topInProof_131 skelInProof_2 hCardConditionIdentity_3 arithmeticAbelianHeights_28
  have containsSpecialLinearLog : ContainsSpecialLinearImpl := topInProof_93 skelInProof_9 hTopInProof_32
  have hFormHeightIdentity_2 : ConeFintypeDecEqLabelData := topInProof_97 formHeightImpl containsSpecialLinearLog
  have hTopInProof_22 : SubmoduleSpanCondition_38 := topInProof_118 hSub
  have hTopInProof_34 : TopologicalSpaceLinearIndependent := topInProof_77 skelInProof_9 hTopInProof_22 skelInProof_2 hTopInProof_2
  have hTopInProof_39 : SubmoduleSpanCondition_40 := topInProof_109 hTopInProof_19 hTopInProof_34
  have kInProof_5 : SubringMatrixCondition_2 := topInProof_82 hTopInProof_22
  have hTopInProof_36 : MonomialOrderBasisCondition_3 := topInProof_129
  have hMatrixIdentity_40 : MatrixInProof_2 := topInProof_102
  have hTopInProof_29 : ValuationSubringValuationCondition_7 := topInProof_81 baseInProof_25 ihInProof_3 hRootInProof_3
  have hFilterConditionIdentity : FilterCondition := topInProof_101 baseInProof_25 hGaugeIdentity hTopInProof_19 hTopInProof_29
  have argumentInProof_2 : MatrixDerivationCondition := topInProof_91 baseInProof_25 hGaugeIdentity hFilterConditionIdentity
  have hFormHeightIdentity_5 : CardCondition_66 := topInProof_115 formHeightImpl hCardConditionIdentity_3 hTopInProof_32
  have hFormHeightIdentity_6 : SubmoduleFinrankCondition_10 := topInProof_112 formHeightImpl skelInProof_9 hTopInProof_19 hMatrixIdentity_40 hTopInProof_36 argumentInProof_2 hTopInProof_14 hFormHeightIdentity_5
  have boundsInProof : CountImpl := topInProof_119
  have hTopInProof_27 : MonomialOrderBasisCondition_4 := topInProof_114 boundsInProof hTopInProof_32
  have hTopInProof_24 : FinrankSubmoduleCondition_3 := topInProof_83 skelInProof_9 hTopInProof_19 hMatrixIdentity_40 hTopInProof_36 argumentInProof_2 hTopInProof_17 hTopInProof_27
  have hTopInProof_37 : SubmoduleFinrankCondition_9 := topInProof_116 hTopInProof_19 containsSpecialLinearLog
  have hTopInProof_26 : BasisEffectiveFormCondition := topInProof_130 hTopInProof_19
  have hTopInProof_28 : BasisMonomialOrderCondition := topInProof_80
  have hTopInProof_13 : BasisSubmoduleCondition := topInProof_90 skelInProof_9 hTopInProof_19 hTopInProof_28
  have hFormHeightIdentity_7 : BasisBoundConditionCondition := topInProof_96 topInProof_138 formHeightImpl hFormHeightIdentity_2 skelInProof_9 hTopInProof_19 hTopInProof_28 hTopInProof_39 kInProof_5 hTopInProof_36 argumentInProof_2 hFormHeightIdentity_6 hTopInProof_24 hTopInProof_37 hTopInProof_26
  exact ⟨hTopInProof_13, hFormHeightIdentity_7⟩

end Arithmetic.Parshin.LatticeChernInequality
