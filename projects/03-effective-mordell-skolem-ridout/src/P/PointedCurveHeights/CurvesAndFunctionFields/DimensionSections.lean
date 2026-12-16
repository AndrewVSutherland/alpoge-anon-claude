import P.PointedCurveHeights.FunctionFieldModels.EtaleChart

namespace Arithmetic.SmoothCurve
open MilnorWood

structure DegreeMvPolynomialCondition : Prop where
  closure : Field.ValuationSubringIdealCondition_2
  slope : Field.LaurentSeriesOrderTheory.SubgroupEquivBoxPminData
  regular : Field.RegularImpl
  gEqInl : Field.ValuationSubringFintyCondition

def ArithmeticCondition_109 : Prop := DegreeMvPolynomialCondition → EvenLatticeCondition
def IsCMConditionSchemeSettingCondition : Prop := SubringIsDedekindDomainCondition → ClsPrimesCondition
def ArithmeticConditionCondition_105 : Prop := DegreeMvPolynomialCondition → EvenLatticeCondition → SubringIsDedekindDomainCondition → TranscendentalElimConditionCondition
def ArithmeticConditionCondition_23 : Prop := TranscendentalElimConditionCondition → SubringIsDedekindDomainCondition → primeAlgebraicNumbers
def ArithmeticConditionCondition_67 : Prop := SubringIsDedekindDomainCondition → ClsPrimesCondition → primeAlgebraicNumbers → LinearIndependentAdjoinCondition
def ArithmeticConditionCondition_13 : Prop := DegreeMvPolynomialCondition → EvenLatticeCondition → TranscendentalElimConditionCondition → primeAlgebraicNumbers → CastPosDefCondition
def SchemeSettingIsCMConditionCondition : Prop := DegreeMvPolynomialCondition → EvenLatticeCondition → TranscendentalElimConditionCondition → DepSubalgebraEndDegreeDepData
def ArithmeticCondition_10 : Prop := DegreeMvPolynomialCondition → EvenLatticeCondition → TranscendentalElimConditionCondition → SubringIsDedekindDomainCondition → ClsPrimesCondition → primeAlgebraicNumbers → IsHomogeneousGenCondition_2
def ArithmeticConditionCondition_77 : Prop := EvenLatticeCondition → primeAlgebraicNumbers → ValuationSubringOverCondition_8
def ArithmeticConditionCondition_103 : Prop := DegreeMvPolynomialCondition → EvenLatticeCondition → TranscendentalElimConditionCondition → SubringIsDedekindDomainCondition → IsHomogeneousGenCondition_2 → ValuationSubringOverCondition_8 → NumberFieldIsIntegralCondition
def ArithmeticConditionCondition_75 : Prop := EvenLatticeCondition → TranscendentalElimConditionCondition → LinearIndependentAdjoinCondition → CastPosDefCondition → DepSubalgebraEndDegreeDepData → NumberFieldIsIntegralCondition → PerfectFieldIsFunctionFieldCondition
def ArithmeticConditionCondition_93 : Prop := EvenLatticeCondition → SubringIsDedekindDomainCondition → primeAlgebraicNumbers → SubalgebraSmoothCondition
def ArithmeticCondition_188 : Prop := EvenLatticeCondition → NumberFieldHeightOneSpectrum
def ArithmeticConditionCondition_111 : Prop := EvenLatticeCondition → NumberFieldHeightOneSpectrum → IsPushoutIsFunctionFieldCondition
def ArithmeticConditionCondition_101 : Prop := DegreeMvPolynomialCondition → TranscendentalElimConditionCondition → PerfectFieldIsFunctionFieldCondition → SubalgebraSmoothCondition → IsPushoutIsFunctionFieldCondition → ArithmeticSmoothCurveCondition_11
def DegreeLeCondition : Prop := TranscendentalElimConditionCondition → SubringIsDedekindDomainCondition → ClsPrimesCondition → primeAlgebraicNumbers → CastPosDefCondition → InfinitePlaceExpCondition
def ArithmeticCondition_167 : Prop := primeAlgebraicNumbers → ValuationSubringFiniteDimensional
def DegreeLeBoundedDegreeCondition_2 : Prop := DegreeMvPolynomialCondition → EvenLatticeCondition → TranscendentalElimConditionCondition → primeAlgebraicNumbers → InfinitePlaceExpCondition → ValuationSubringFiniteDimensional → IsFunctionFieldValuationSubring
def DegreeLeBoundedDegreeCondition_3 : Prop := DegreeMvPolynomialCondition → EvenLatticeCondition → TranscendentalElimConditionCondition → TranscendentalFiniteDimensional_2
def DegreeLeBoundedDegreeCondition : Prop := DegreeMvPolynomialCondition → PerfectFieldIsFunctionFieldCondition → IsPushoutIsFunctionFieldCondition → ArithmeticSmoothCurveCondition_11 → DegreeLeImpl → ValuationSubringSurjectiveCondition →
  NumberFieldIsAlgClosureCondition_2
def CardConditionSchemeSettingCondition : Prop := IsDomainIsDiscreteValuationRing_4 → BoundedDegreeImpl → FiniteDimensionalSubalgebraCondition
def MatrixFilterConditionCondition_3 : Prop := IsDomainIsIntegrallyClosedCondition_3 → AevalToRingHomCondition_2 → ModelAdjoinCondition
def MatrixFilterConditionCondition_2 : Prop := IsDomainIsIntegrallyClosedCondition_3 → AevalToRingHomCondition_2 → ValuationSubringSurjectiveCondition → MatrixInProof_4
def FilterConditionCondition_3 : Prop := IsDomainIsIntegrallyClosedCondition_3 → AevalToRingHomCondition_2 → ValuationSubringSurjectiveCondition → FilterCondition
def FilterConditionCondition_14 : Prop := FilterCondition → AevalToRingHomCondition_2 → ValuationSubringSurjectiveCondition → ModelSubalgebraCondition_2
def FilterConditionCondition_22 : Prop := SubringIsDedekindDomainCondition → IsDomainIsIntegrallyClosedCondition_3 → ValuationSubringSurjectiveCondition → ModelAdjoinCondition → FilterCondition → ModelSubalgebraCondition_2 → ModelValuationSubringCondition_2
def BirationalLiftConditionCondition : Prop := FilterCondition → ModelDominatesCondition
def FilterConditionGenerateCondition : Prop := TranscendentalElimConditionCondition → primeAlgebraicNumbers → ValuationSubringSurjectiveCondition → FilterCondition → ModelTranscendentalCondition
def GenerateFilterConditionCondition_2 : Prop := TranscendentalElimConditionCondition → primeAlgebraicNumbers → SubringIsDedekindDomainCondition → ClsPrimesCondition → ModelAdjoinCondition → ValuationSubringIntComputablePred
def GroundCoreConditionCondition : Prop := TranscendentalElimConditionCondition → SubringIsDedekindDomainCondition → ValuationSubringSurjectiveCondition → ModelDominatesCondition → ModelTranscendentalCondition → ValuationSubringIntComputablePred → ModelValuationSubringCondition
def GenerateFilterConditionCondition : Prop := EvenLatticeCondition → TranscendentalElimConditionCondition → FiniteDimensionalSubalgebraCondition → GenerateImpl → ValuationSubringIntComputablePred → ModelValuationSubringCondition → EvalConditionCondition_2
def GroundLiftCondition : Prop := EvenLatticeCondition → TranscendentalElimConditionCondition → primeAlgebraicNumbers → FilterCondition → ValuationSubringSurjectiveCondition → EvalConditionCondition_2 → DegSubSummableDegData
def ArithmeticCondition_38 : Prop := NumberFieldHeightOneSpectrum → IsDomainIsIntegrallyClosedCondition_3 → IsDomainIsDiscreteValuationRing_4 → BoundedDegreeImpl → FilterCondition → ModelSubmoduleCondition
def RegularCondition_5 : Prop := FilterCondition → ValuationSubringSurjectiveCondition → ModelSubmoduleCondition → ModelSubmoduleCondition_2
def FilterConditionModelCondition_3 : Prop := primeAlgebraicNumbers → FilterCondition → ValuationSubringSurjectiveCondition → ModelValuationSubringCondition_2 → ModelTranscendentalCondition → DegSubSummableDegData → ModelTranscendentalCondition_2
def FilterConditionModelCondition_2 : Prop := DegreeMvPolynomialCondition → EvenLatticeCondition → ValuationSubringFiniteDimensional → TranscendentalFiniteDimensional_2 → FilterCondition → ModelTranscendentalCondition → DegSubSummableDegData → ModelSubmoduleCondition_2 →
  ModelTranscendentalCondition_3
def ModelConditionFilterCondition_2 : Prop := EvenLatticeCondition → ModelDominatesCondition → DegSubSummableDegData → ModelTranscendentalCondition_2 → ModelTranscendentalCondition_3 → ModelCondition_6
def ModelConditionFilterCondition_3 : Prop := NumberFieldHeightOneSpectrum → IsPushoutIsFunctionFieldCondition → RingAutAlgebraicNumbersCondition → AdjoinRootAlgebraMapCondition → ModelMonicCondition_2
def ModelConditionFilterCondition : Prop := ValuationSubringSurjectiveCondition → RingAutAlgebraicNumbersCondition → ModelMonicCondition_2 → ModelCondition_6 → ModelMonicCondition
def FilterConditionModelCondition : Prop := ValuationSubringSurjectiveCondition → FilterCondition → ModelMonicCondition → ModelIsFunctionFieldCondition
def ArithmeticConditionCondition_22 : Prop := SubringIsDedekindDomainCondition → AevalToRingHomCondition → ValuationSubringSurjectiveCondition → ModelAdjoinCondition → FilterCondition → IntermediateFieldAdjoinCondition_3
def ModelConditionDegreeLeCondition : Prop := ModelValuationSubringCondition_2 → IntermediateFieldAdjoinCondition_3 → ModelSubmoduleCondition_8
def ModelConditionCondition_12 : Prop := EvenLatticeCondition → PerfectFieldIsFunctionFieldCondition → ModelAdjoinCondition → ModelSubmoduleCondition_2 → IntermediateFieldAdjoinCondition_3 → ModelSubmoduleCondition_8 → ModelCondition_4
def DegreeLeModelConditionCondition : Prop := EvenLatticeCondition → PerfectFieldIsFunctionFieldCondition → IsFunctionFieldValuationSubring → TranscendentalFiniteDimensional_2 → DegreeLeImpl → ModelSubmoduleCondition_2 → ModelTranscendentalCondition_2 →
  ModelTranscendentalCondition_3 → ModelIsFunctionFieldCondition → ModelCondition_4 → DifferentiableOnIccCondition
def MatrixFilterConditionCondition : Prop := PerfectFieldIsFunctionFieldCondition → MatrixInProof_4 → FilterCondition → DifferentiableOnIccCondition → NumberFieldIsDedekindDomainCondition_2 → InlConditionLamCondition
def EtaleChartCondition : Prop := DegreeMvPolynomialCondition → TranscendentalElimConditionCondition → PerfectFieldIsFunctionFieldCondition → SubalgebraSmoothCondition → NumberFieldFinitePlaceCondition_22
def ArithmeticCondition_15 : Prop := AlgebraMapCondition_3 → PrimeSubfieldCondition_3 → EtaleChart → NumberFieldEqnConditionCondition
def EtaleChartBirationalCondition : Prop := IsOpenImmersionIsIntegralCondition → SmoothOfRelativeDimensionCondition
def EtaleChartBirationalCondition_2 : Prop := SubringIsDedekindDomainCondition → AevalToRingHomCondition_2 → IsDomainIsIntegrallyClosedCondition_3 → AlgebraMapCondition_3 → PrimeSubfieldCondition_3 → EtaleChart → SmoothCurveFieldCondition
def LiftCountCondition_2 : Prop := SmoothCurveFieldCondition → AlgOfSizeQuotOfSizeCondition
def BirationalCondition : Prop := SubringIsDedekindDomainCondition → primeAlgebraicNumbers → PrimeSubfieldCondition_3 → SmoothCurveFieldCondition → PerfectFieldSmoothCurveCondition_5
def FamIndepCondition : Prop := SmoothCurveFieldCondition → SpaceAnalyticAtCondition
def BirationalLiftConditionCondition_2 : Prop := SpaceAnalyticAtCondition → BirationalImpl
def ArithmeticCondition_37 : Prop := LocalizationAwayCarrier → MaxCandidateOrderCondition
def BirationalCMFieldPropertiesCondition_7 : Prop := LocalizationAwayCarrier → IsSeparatedCondition → AdjoinIntegralClosureCondition
def BirationalCMFieldPropertiesCondition_4 : Prop := LocalizationAwayCarrier → ValuationSubringIsPullbackCondition
def BirationalCMFieldPropertiesCondition : Prop := NumberFieldHeightOneSpectrum → PerfectFieldIsFunctionFieldCondition_3
def BirationalCMFieldPropertiesCondition_2 : Prop := DegreeMvPolynomialCondition → EvenLatticeCondition → TranscendentalElimConditionCondition → SubalgebraSmoothCondition → AdjoinIntegralClosureCondition → PerfectFieldIsFunctionFieldCondition_3 → PerfectFieldIsFunctionFieldCondition_2
def BirationalCMFieldPropertiesCondition_9 : Prop := BirationalImpl → WittVectorData
def CMFieldPropertiesBirationalCondition : Prop := PerfectFieldIsFunctionFieldCondition → SmoothCurveFieldCondition → SmoothCurveFieldCondition_2 → AlgOfSizeQuotOfSizeCondition → FunctionFieldGenusAndPoints
def BirationalCMFieldPropertiesCondition_6 : Prop := primeAlgebraicNumbers → IsDiscreteValuationRingOrder → PrimeSubfieldCondition_3 → SmoothCurveFieldCondition → AlgOfSizeQuotOfSizeCondition → PerfectFieldSmoothCurveCondition
def BirationalCMFieldPropertiesCondition_3 : Prop := MaxCandidateOrderCondition → PerfectFieldIsFunctionFieldCondition_2 → InjectiveSupportMonomialCondition
def BirationalCMFieldPropertiesCondition_8 : Prop := PerfectFieldIsFunctionFieldCondition → PerfectFieldSmoothCurveCondition_5 → BirationalImpl → MaxCandidateOrderCondition → PerfectFieldIsFunctionFieldCondition_2 → FunctionFieldGenusAndPoints → PerfectFieldSmoothCurveCondition_3
def BirationalCMFieldPropertiesCondition_5 : Prop := InlConditionLamCondition → NumberFieldFinitePlaceCondition_22 → NumberFieldEqnConditionCondition → IsOpenImmersionIsIntegralCondition → SmoothOfRelativeDimensionCondition → BirationalImpl → MaxCandidateOrderCondition →
  AdjoinIntegralClosureCondition → ValuationSubringIsPullbackCondition → PerfectFieldIsFunctionFieldCondition_2 → FunctionFieldGenusAndPoints → NumberFieldSmoothCurveCondition_2
def MatrixConditionCMFieldProperties : Prop := PerfectFieldIsFunctionFieldCondition → MatrixCondition_5 → FunctionFieldGenusAndPoints → PerfectFieldSmoothCurveCondition → InjectiveSupportMonomialCondition → NumberFieldSmoothCurveCondition_2 → NumberFieldIsDedekindDomainCondition_2 →
  ArithmeticSmoothCurveCondition_6

structure BirationalData : Prop where
  arithmeticCondition_58 : ArithmeticCondition_109
  dimensionInProof_63 : SubringIsDedekindDomainCondition
  dimensionInProof_78 : IsCMConditionSchemeSettingCondition
  dimensionInProof_52 : ArithmeticConditionCondition_105
  dimensionInProof_29 : ArithmeticConditionCondition_23
  dimensionInProof_61 : ArithmeticConditionCondition_67
  dimensionInProof_57 : ArithmeticConditionCondition_13
  dimensionInProof_55 : SchemeSettingIsCMConditionCondition
  arithmeticCondition_43 : ArithmeticCondition_10
  dimensionInProof_31 : ArithmeticConditionCondition_77
  dimensionInProof_32 : ArithmeticConditionCondition_103
  dimensionInProof_77 : ArithmeticConditionCondition_75
  dimensionInProof_69 : ArithmeticConditionCondition_93
  arithmeticCondition_45 : ArithmeticCondition_188
  dimensionInProof_83 : ArithmeticConditionCondition_111
  dimensionInProof_50 : ArithmeticConditionCondition_101
  dimensionInProof_30 : AdjoinRangeCondition_2
  dimensionInProof_36 : DegreeLeCondition
  arithmeticCondition_51 : ArithmeticCondition_167
  dimensionInProof_47 : DegreeLeBoundedDegreeCondition_2
  dimensionInProof_64 : DegreeLeBoundedDegreeCondition_3
  dimensionInProof_87 : IsDiscreteValuationRingOrder
  degreeLe_3 : DegreeLeImpl
  matrixCondition_38 : MatrixCondition_5
  dimensionInProof_39 : ValuationSubringSurjectiveCondition
  dimensionInProof_108 : DegreeLeBoundedDegreeCondition
  dimensionInProof_103 : IsDomainIsIntegrallyClosedCondition_3
  dimensionInProof_27 : AevalToRingHomCondition_2
  dimensionInProof_74 : AevalToRingHomCondition
  dimensionInProof_107 : IsDomainIsDiscreteValuationRing_4
  boundedDegree_54 : BoundedDegreeImpl
  dimensionInProof_49 : CardConditionSchemeSettingCondition
  generateInProof_2 : GenerateImpl
  dimensionInProof_92 : MatrixFilterConditionCondition_3
  dimensionInProof_66 : MatrixFilterConditionCondition_2
  dimensionInProof_51 : FilterConditionCondition_3
  dimensionInProof_85 : FilterConditionCondition_14
  dimensionInProof_41 : FilterConditionCondition_22
  dimensionInProof_91 : BirationalLiftConditionCondition
  dimensionInProof_88 : FilterConditionGenerateCondition
  dimensionInProof_89 : GenerateFilterConditionCondition_2
  dimensionInProof_43 : GroundCoreConditionCondition
  dimensionInProof_44 : GenerateFilterConditionCondition
  dimensionInProof_71 : GroundLiftCondition
  arithmeticCondition_52 : ArithmeticCondition_38
  regularCondition_4 : RegularCondition_5
  dimensionInProof_67 : FilterConditionModelCondition_3
  dimensionInProof_62 : FilterConditionModelCondition_2
  dimensionInProof_37 : ModelConditionFilterCondition_2
  dimensionInProof_75 : RingAutAlgebraicNumbersCondition
  dimensionInProof_82 : AdjoinRootAlgebraMapCondition
  dimensionInProof_35 : ModelConditionFilterCondition_3
  dimensionInProof_34 : ModelConditionFilterCondition
  dimensionInProof_28 : FilterConditionModelCondition
  dimensionInProof_40 : ArithmeticConditionCondition_22
  dimensionInProof_93 : ModelConditionDegreeLeCondition
  dimensionInProof_70 : ModelConditionCondition_12
  dimensionInProof_80 : DegreeLeModelConditionCondition
  dimensionInProof_95 : NumberFieldIsDedekindDomainCondition_2
  dimensionInProof_81 : MatrixFilterConditionCondition
  dimensionInProof_79 : EtaleChartCondition
  dimensionInProof_60 : AlgebraMapCondition_3
  dimensionInProof_48 : PrimeSubfieldCondition_3
  etaleChart_3 : EtaleChart
  arithmeticCondition_55 : ArithmeticCondition_15
  dimensionInProof_99 : IsOpenImmersionIsIntegralCondition
  dimensionInProof_102 : EtaleChartBirationalCondition
  dimensionInProof_58 : EtaleChartBirationalCondition_2
  dimensionInProof_33 : SmoothCurveFieldCondition_2
  dimensionInProof_76 : LiftCountCondition_2
  birationalCondition : BirationalCondition
  dimensionInProof_54 : FamIndepCondition
  dimensionInProof_65 : BirationalLiftConditionCondition_2
  dimensionInProof_26 : LocalizationAwayCarrier
  arithmeticCondition_36 : ArithmeticCondition_37
  dimensionInProof_97 : IsSeparatedCondition
  dimensionInProof_94 : BirationalCMFieldPropertiesCondition_7
  dimensionInProof_56 : BirationalCMFieldPropertiesCondition_4
  dimensionInProof_42 : BirationalCMFieldPropertiesCondition
  dimensionInProof_101 : BirationalCMFieldPropertiesCondition_2
  dimensionInProof_68 : BirationalCMFieldPropertiesCondition_9
  dimensionInProof_86 : CMFieldPropertiesBirationalCondition
  dimensionInProof_109 : BirationalCMFieldPropertiesCondition_6
  dimensionInProof_46 : BirationalCMFieldPropertiesCondition_3
  dimensionInProof_106 : BirationalCMFieldPropertiesCondition_8
  dimensionInProof_73 : BirationalCMFieldPropertiesCondition_5
  dimensionInProof_105 : MatrixConditionCMFieldProperties

structure EffectiveCaseTorsionCondition : Prop where
  uniformMordellCountSharpEqRoot : FunctionFieldGenusAndPoints
  szpiroCount_3 : PerfectFieldSmoothCurveCondition
  szpiroCount_4 : NumberFieldSmoothCurveCondition_2
  detCastDet : InjectiveSupportMonomialCondition
  szpiroCount_6 : PerfectFieldSmoothCurveCondition_3
  birational : BirationalImpl
  dimensionInProof_178 : ArithmeticSmoothCurveCondition_6
  classes : WittVectorData
  szpiroCount_5 : PerfectFieldIsFunctionFieldCondition
  fieldInProof : IsPushoutIsFunctionFieldCondition
  dimensionInProof_131 : ArithmeticSmoothCurveCondition_11
  intermediateFieldInProof_39 : AdjoinRangeCondition_2
  dimensionInProof_132 : NumberFieldIsAlgClosureCondition_2
  transport : MatrixCondition_5
  standard : TranscendentalElimConditionCondition
  valuationIff_26 : ValuationSubringSurjectiveCondition
  valuationSubringInProof_16 : NumberFieldIsDedekindDomainCondition_2

theorem BirationalData.top (s : BirationalData) (e : DegreeMvPolynomialCondition) : EffectiveCaseTorsionCondition :=
  have dimensionInProof := s.arithmeticCondition_58 e
  have dimensionInProof_5 := s.dimensionInProof_63
  have evalEqZero_47 := s.dimensionInProof_78 dimensionInProof_5
  have dimensionInProof_4 := s.dimensionInProof_52 e dimensionInProof dimensionInProof_5
  have dimensionInProof_8 := s.dimensionInProof_29 dimensionInProof_4 dimensionInProof_5
  have independent' := s.dimensionInProof_61 dimensionInProof_5 evalEqZero_47 dimensionInProof_8
  have dimensionInProof_116 := s.dimensionInProof_57 e dimensionInProof dimensionInProof_4 dimensionInProof_8
  have dimensionInProof_124 := s.dimensionInProof_55 e dimensionInProof dimensionInProof_4
  have generator' := s.arithmeticCondition_43 e dimensionInProof dimensionInProof_4 dimensionInProof_5 evalEqZero_47 dimensionInProof_8
  have dimensionInProof_120 := s.dimensionInProof_31 dimensionInProof dimensionInProof_8
  have dimensionInProof_123 := s.dimensionInProof_32 e dimensionInProof dimensionInProof_4 dimensionInProof_5 generator' dimensionInProof_120
  have dimensionInProof_7 := s.dimensionInProof_77 dimensionInProof dimensionInProof_4 independent' dimensionInProof_116 dimensionInProof_124 dimensionInProof_123
  have dimensionInProof_17 := s.dimensionInProof_69 dimensionInProof dimensionInProof_5 dimensionInProof_8
  have dimensionInProof_24 := s.arithmeticCondition_45 dimensionInProof
  have dimensionInProof_13 := s.dimensionInProof_83 dimensionInProof dimensionInProof_24
  have dimensionInProof_84 := s.dimensionInProof_50 e dimensionInProof_4 dimensionInProof_7 dimensionInProof_17 dimensionInProof_13
  have dimensionInProof_25 := s.dimensionInProof_30
  have dimensionInProof_19 := s.dimensionInProof_36 dimensionInProof_4 dimensionInProof_5 evalEqZero_47 dimensionInProof_8 dimensionInProof_116
  have dimensionInProof_134 := s.arithmeticCondition_51 dimensionInProof_8
  have dimensionInProof_152 := s.dimensionInProof_47 e dimensionInProof dimensionInProof_4 dimensionInProof_8 dimensionInProof_19 dimensionInProof_134
  have dimensionInProof_100 := s.dimensionInProof_64 e dimensionInProof dimensionInProof_4
  have dimensionInProof_16 := s.dimensionInProof_87
  have degreeLe_10 := s.degreeLe_3
  have matrixCondition_41 := s.matrixCondition_38
  have dimensionInProof_18 := s.dimensionInProof_39
  have dimensionInProof_165 := s.dimensionInProof_108 e dimensionInProof_7 dimensionInProof_13 dimensionInProof_84 degreeLe_10 dimensionInProof_18
  have dimensionInProof_104 := s.dimensionInProof_103
  have dimensionInProof_112 := s.dimensionInProof_27
  have dimensionInProof_174 := s.dimensionInProof_74
  have dimensionInProof_125 := s.dimensionInProof_107
  have bounded' := s.boundedDegree_54
  have dimensionInProof_143 := s.dimensionInProof_49 dimensionInProof_125 bounded'
  have generateInProof_3 := s.generateInProof_2
  have dimensionInProof_23 := s.dimensionInProof_92 dimensionInProof_104 dimensionInProof_112
  have matrixInProof_490 := s.dimensionInProof_66 dimensionInProof_104 dimensionInProof_112 dimensionInProof_18
  have filterCondition_3 := s.dimensionInProof_51 dimensionInProof_104 dimensionInProof_112 dimensionInProof_18
  have dimensionInProof_136 := s.dimensionInProof_85 filterCondition_3 dimensionInProof_112 dimensionInProof_18
  have dimensionInProof_59 := s.dimensionInProof_41 dimensionInProof_5 dimensionInProof_104 dimensionInProof_18 dimensionInProof_23 filterCondition_3 dimensionInProof_136
  have dimensionInProof_22 := s.dimensionInProof_91 filterCondition_3
  have dimensionInProof_129 := s.dimensionInProof_88 dimensionInProof_4 dimensionInProof_8 dimensionInProof_18 filterCondition_3
  have match' := s.dimensionInProof_89 dimensionInProof_4 dimensionInProof_8 dimensionInProof_5 evalEqZero_47 dimensionInProof_23
  have dimensionInProof_126 := s.dimensionInProof_43 dimensionInProof_4 dimensionInProof_5 dimensionInProof_18 dimensionInProof_22 dimensionInProof_129 match'
  have dimensionInProof_115 := s.dimensionInProof_44 dimensionInProof dimensionInProof_4 dimensionInProof_143 generateInProof_3 match' dimensionInProof_126
  have dimensionInProof_72 := s.dimensionInProof_71 dimensionInProof dimensionInProof_4 dimensionInProof_8 filterCondition_3 dimensionInProof_18 dimensionInProof_115
  have dimensionInProof_142 := s.arithmeticCondition_52 dimensionInProof_24 dimensionInProof_104 dimensionInProof_125 bounded' filterCondition_3
  have dimension' := s.regularCondition_4 filterCondition_3 dimensionInProof_18 dimensionInProof_142
  have dimensionInProof_138 := s.dimensionInProof_67 dimensionInProof_8 filterCondition_3 dimensionInProof_18 dimensionInProof_59 dimensionInProof_129 dimensionInProof_72
  have dimensionInProof_144 := s.dimensionInProof_62 e dimensionInProof dimensionInProof_134 dimensionInProof_100 filterCondition_3 dimensionInProof_129 dimensionInProof_72 dimension'
  have modelCondition_4 := s.dimensionInProof_37 dimensionInProof dimensionInProof_22 dimensionInProof_72 dimensionInProof_138 dimensionInProof_144
  have dimensionInProof_164 := s.dimensionInProof_75
  have dimensionInProof_168 := s.dimensionInProof_82
  have dimensionInProof_147 := s.dimensionInProof_35 dimensionInProof_24 dimensionInProof_13 dimensionInProof_164 dimensionInProof_168
  have dimensionInProof_121 := s.dimensionInProof_34 dimensionInProof_18 dimensionInProof_164 dimensionInProof_147 modelCondition_4
  have dimensionInProof_119 := s.dimensionInProof_28 dimensionInProof_18 filterCondition_3 dimensionInProof_121
  have derive' := s.dimensionInProof_40 dimensionInProof_5 dimensionInProof_174 dimensionInProof_18 dimensionInProof_23 filterCondition_3
  have dimensionInProof_161 := s.dimensionInProof_93 dimensionInProof_59 derive'
  have modelCondition_8 := s.dimensionInProof_70 dimensionInProof dimensionInProof_7 dimensionInProof_23 dimension' derive' dimensionInProof_161
  have wideInProof := s.dimensionInProof_80 dimensionInProof dimensionInProof_7 dimensionInProof_152 dimensionInProof_100 degreeLe_10 dimension' dimensionInProof_138
    dimensionInProof_144 dimensionInProof_119 modelCondition_8
  have dimensionInProof_96 := s.dimensionInProof_95
  have dimensionInProof_15 := s.dimensionInProof_81 dimensionInProof_7 matrixInProof_490 filterCondition_3 wideInProof dimensionInProof_96
  have dimensionInProof_166 := s.dimensionInProof_79 e dimensionInProof_4 dimensionInProof_7 dimensionInProof_17
  have valuationLtOne_25 := s.dimensionInProof_60
  have sections' := s.dimensionInProof_48
  have etaleChart := s.etaleChart_3
  have dimensionInProof_139 := s.arithmeticCondition_55 valuationLtOne_25 sections' etaleChart
  have dimensionInProof_20 := s.dimensionInProof_99
  have dimensionInProof_21 := s.dimensionInProof_102 dimensionInProof_20
  have dimensionInProof_2 := s.dimensionInProof_58 dimensionInProof_5 dimensionInProof_112 dimensionInProof_104 valuationLtOne_25 sections' etaleChart
  have dimensionInProof_14 := s.dimensionInProof_33
  have mkHu_2 := s.dimensionInProof_76 dimensionInProof_2
  have dimensionInProof_158 := s.birationalCondition dimensionInProof_5 dimensionInProof_8 sections' dimensionInProof_2
  have existsToAlgebraIsAlgebraic := s.dimensionInProof_54 dimensionInProof_2
  have birationalInProof_31 := s.dimensionInProof_65 existsToAlgebraIsAlgebraic
  have dimensionInProof_98 := s.dimensionInProof_26
  have dimensionInProof_9 := s.arithmeticCondition_36 dimensionInProof_98
  have dimensionInProof_38 := s.dimensionInProof_97
  have dimensionInProof_10 := s.dimensionInProof_94 dimensionInProof_98 dimensionInProof_38
  have dimensionInProof_12 := s.dimensionInProof_56 dimensionInProof_98
  have dimensionInProof_157 := s.dimensionInProof_42 dimensionInProof_24
  have dimensionInProof_11 := s.dimensionInProof_101 e dimensionInProof dimensionInProof_4 dimensionInProof_17 dimensionInProof_10 dimensionInProof_157
  have dimensionInProof_135 := s.dimensionInProof_68 birationalInProof_31
  have words' := s.dimensionInProof_86 dimensionInProof_7 dimensionInProof_2 dimensionInProof_14 mkHu_2
  have dimensionInProof_6 := s.dimensionInProof_109 dimensionInProof_8 dimensionInProof_16 sections' dimensionInProof_2 mkHu_2
  have dimensionInProof_45 := s.dimensionInProof_46 dimensionInProof_9 dimensionInProof_11
  have dimensionInProof_122 := s.dimensionInProof_106 dimensionInProof_7 dimensionInProof_158 birationalInProof_31 dimensionInProof_9 dimensionInProof_11 words'
  have dimensionInProof_53 := s.dimensionInProof_73 dimensionInProof_15 dimensionInProof_166 dimensionInProof_139 dimensionInProof_20 dimensionInProof_21 birationalInProof_31 dimensionInProof_9
    dimensionInProof_10 dimensionInProof_12 dimensionInProof_11 words'
  have dimensionInProof_148 := s.dimensionInProof_105 dimensionInProof_7 matrixCondition_41 words' dimensionInProof_6 dimensionInProof_45 dimensionInProof_53 dimensionInProof_96
  ⟨words', dimensionInProof_6, dimensionInProof_53, dimensionInProof_45, dimensionInProof_122, birationalInProof_31, dimensionInProof_148, dimensionInProof_135, dimensionInProof_7,
    dimensionInProof_13, dimensionInProof_84, dimensionInProof_25, dimensionInProof_165, matrixCondition_41, dimensionInProof_4, dimensionInProof_18, dimensionInProof_96⟩

end Arithmetic.SmoothCurve
