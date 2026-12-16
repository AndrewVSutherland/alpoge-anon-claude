import P.PointedCurveHeights.CurvesDiscsAndForms.GenusCondition

namespace Arithmetic.SmoothCurve
open MilnorWood

structure CellsGenusHaveIPrimeDimensionData : Prop extends DegreeMvPolynomialCondition where
  cells : GenusImpl.NormalForms.TopIntSmulSubData
  haveIPrime : Field.NumberFieldPlaceCondition
  dimensionInProof_3 : Field.OrderCondition_3
  cardLeDistBound : Field.IsIntegrallyClosedCondition
  dimensionInProof_150 : Field.ModelSubmoduleCondition_2
  expansion : Field.IsDomainEvalCondition
  dimensionInProof_160 : Field.LaurentSeriesOrderTheory.CastPosDefCondition

structure IndependentGeneratorDimensionData : Prop extends CellsGenusHaveIPrimeDimensionData where
  dimensionInProof : EvenLatticeCondition
  dimensionInProof_5 : SubringIsDedekindDomainCondition
  evalEqZero_47 : ClsPrimesCondition
  dimensionInProof_4 : TranscendentalElimConditionCondition
  dimensionInProof_8 : primeAlgebraicNumbers
  independent' : LinearIndependentAdjoinCondition
  dimensionInProof_116 : CastPosDefCondition
  dimensionInProof_124 : DepSubalgebraEndDegreeDepData
  generator' : IsHomogeneousGenCondition_2
  dimensionInProof_120 : ValuationSubringOverCondition_8
  dimensionInProof_123 : NumberFieldIsIntegralCondition
  dimensionInProof_7 : PerfectFieldIsFunctionFieldCondition
  dimensionInProof_17 : SubalgebraSmoothCondition
  dimensionInProof_24 : NumberFieldHeightOneSpectrum
  dimensionInProof_13 : IsPushoutIsFunctionFieldCondition
  dimensionInProof_84 : ArithmeticSmoothCurveCondition_11
  dimensionInProof_25 : AdjoinRangeCondition_2
  dimensionInProof_19 : InfinitePlaceExpCondition
  dimensionInProof_134 : ValuationSubringFiniteDimensional
  dimensionInProof_152 : IsFunctionFieldValuationSubring
  dimensionInProof_100 : TranscendentalFiniteDimensional_2
  dimensionInProof_16 : IsDiscreteValuationRingOrder
  degreeLe_10 : DegreeLeImpl
  matrixCondition_41 : MatrixCondition_5
  dimensionInProof_18 : ValuationSubringSurjectiveCondition
  dimensionInProof_165 : NumberFieldIsAlgClosureCondition_2
  dimensionInProof_104 : IsDomainIsIntegrallyClosedCondition_3
  dimensionInProof_112 : AevalToRingHomCondition_2
  dimensionInProof_174 : AevalToRingHomCondition
  dimensionInProof_125 : IsDomainIsDiscreteValuationRing_4
  bounded' : BoundedDegreeImpl
  dimensionInProof_143 : FiniteDimensionalSubalgebraCondition
  generateInProof_3 : GenerateImpl
  dimensionInProof_23 : ModelAdjoinCondition
  matrixInProof_490 : MatrixInProof_4
  filterCondition_3 : FilterCondition
  dimensionInProof_136 : ModelSubalgebraCondition_2
  dimensionInProof_59 : ModelValuationSubringCondition_2
  dimensionInProof_22 : ModelDominatesCondition
  dimensionInProof_129 : ModelTranscendentalCondition
  match' : ValuationSubringIntComputablePred
  dimensionInProof_126 : ModelValuationSubringCondition
  dimensionInProof_115 : EvalConditionCondition_2
  dimensionInProof_72 : DegSubSummableDegData
  dimensionInProof_142 : ModelSubmoduleCondition
  dimension' : ModelSubmoduleCondition_2
  dimensionInProof_138 : ModelTranscendentalCondition_2
  dimensionInProof_144 : ModelTranscendentalCondition_3
  modelCondition_4 : ModelCondition_6
  dimensionInProof_164 : RingAutAlgebraicNumbersCondition
  dimensionInProof_168 : AdjoinRootAlgebraMapCondition
  dimensionInProof_147 : ModelMonicCondition_2
  dimensionInProof_121 : ModelMonicCondition
  dimensionInProof_119 : ModelIsFunctionFieldCondition
  derive' : IntermediateFieldAdjoinCondition_3
  dimensionInProof_161 : ModelSubmoduleCondition_8
  modelCondition_8 : ModelCondition_4
  wideInProof : DifferentiableOnIccCondition
  dimensionInProof_96 : NumberFieldIsDedekindDomainCondition_2
  dimensionInProof_15 : InlConditionLamCondition
  dimensionInProof_166 : NumberFieldFinitePlaceCondition_22
  valuationLtOne_25 : AlgebraMapCondition_3
  sections' : PrimeSubfieldCondition_3
  etaleChart : EtaleChart
  dimensionInProof_139 : NumberFieldEqnConditionCondition
  dimensionInProof_20 : IsOpenImmersionIsIntegralCondition
  dimensionInProof_21 : SmoothOfRelativeDimensionCondition
  dimensionInProof_2 : SmoothCurveFieldCondition
  dimensionInProof_14 : SmoothCurveFieldCondition_2
  mkHu_2 : AlgOfSizeQuotOfSizeCondition
  dimensionInProof_158 : PerfectFieldSmoothCurveCondition_5
  existsToAlgebraIsAlgebraic : SpaceAnalyticAtCondition
  birationalInProof_31 : BirationalImpl
  dimensionInProof_98 : LocalizationAwayCarrier
  dimensionInProof_9 : MaxCandidateOrderCondition
  dimensionInProof_38 : IsSeparatedCondition
  dimensionInProof_10 : AdjoinIntegralClosureCondition
  dimensionInProof_12 : ValuationSubringIsPullbackCondition
  dimensionInProof_157 : PerfectFieldIsFunctionFieldCondition_3
  dimensionInProof_11 : PerfectFieldIsFunctionFieldCondition_2
  dimensionInProof_135 : WittVectorData
  words' : FunctionFieldGenusAndPoints
  dimensionInProof_6 : PerfectFieldSmoothCurveCondition
  dimensionInProof_45 : InjectiveSupportMonomialCondition
  dimensionInProof_122 : PerfectFieldSmoothCurveCondition_3
  dimensionInProof_53 : NumberFieldSmoothCurveCondition_2
  dimensionInProof_148 : ArithmeticSmoothCurveCondition_6

theorem BirationalData.before (s : BirationalData) (f : CellsGenusHaveIPrimeDimensionData) : IndependentGeneratorDimensionData :=
  have e := f.toDegreeMvPolynomialCondition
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
  ⟨f, dimensionInProof, dimensionInProof_5, evalEqZero_47, dimensionInProof_4, dimensionInProof_8, independent', dimensionInProof_116, dimensionInProof_124, generator', dimensionInProof_120,
    dimensionInProof_123, dimensionInProof_7, dimensionInProof_17, dimensionInProof_24, dimensionInProof_13, dimensionInProof_84, dimensionInProof_25, dimensionInProof_19, dimensionInProof_134,
    dimensionInProof_152, dimensionInProof_100, dimensionInProof_16, degreeLe_10, matrixCondition_41, dimensionInProof_18, dimensionInProof_165, dimensionInProof_104,
    dimensionInProof_112, dimensionInProof_174, dimensionInProof_125, bounded', dimensionInProof_143, generateInProof_3, dimensionInProof_23, matrixInProof_490, filterCondition_3,
    dimensionInProof_136, dimensionInProof_59, dimensionInProof_22, dimensionInProof_129, match', dimensionInProof_126, dimensionInProof_115, dimensionInProof_72, dimensionInProof_142, dimension',
    dimensionInProof_138, dimensionInProof_144, modelCondition_4, dimensionInProof_164, dimensionInProof_168, dimensionInProof_147, dimensionInProof_121,
    dimensionInProof_119, derive', dimensionInProof_161, modelCondition_8, wideInProof, dimensionInProof_96, dimensionInProof_15, dimensionInProof_166, valuationLtOne_25,
    sections', etaleChart, dimensionInProof_139, dimensionInProof_20, dimensionInProof_21, dimensionInProof_2, dimensionInProof_14, mkHu_2,
    dimensionInProof_158, existsToAlgebraIsAlgebraic, birationalInProof_31, dimensionInProof_98, dimensionInProof_9, dimensionInProof_38, dimensionInProof_10, dimensionInProof_12, dimensionInProof_157,
    dimensionInProof_11, dimensionInProof_135, words', dimensionInProof_6, dimensionInProof_45, dimensionInProof_122, dimensionInProof_53, dimensionInProof_148⟩

def ArithmeticSmoothCurveCondition_25 : Prop := IndependentGeneratorDimensionData → OrderTranscendentalCondition
def ArithmeticSmoothCurveCondition_28 : Prop := IndependentGeneratorDimensionData → OrderTranscendentalCondition → PerfectFieldTranscendentalCondition
def DerivativeConditionCondition : Prop := IndependentGeneratorDimensionData → OrderTranscendentalCondition → StepSubmoduleSystemCondition
def ArithmeticSmoothCurveCondition_24 : Prop := IndependentGeneratorDimensionData → ValuationSubringSmoothCondition
def ArithmeticSmoothCurveCondition_54 : Prop := IndependentGeneratorDimensionData → ValuationSubringSurjectiveCondition_4
def ArithmeticSmoothCurveCondition_72 : Prop := IndependentGeneratorDimensionData → OrderTranscendentalCondition → ValuationSubringOrderCondition_2
def ModelConditionCondition_80 : Prop := IndependentGeneratorDimensionData → ModelValuationSubringCondition_6
def ModelConditionCondition_58 : Prop := IndependentGeneratorDimensionData → ModelValuationSubringCondition_7
def ModelConditionCondition_27 : Prop := IndependentGeneratorDimensionData → ModelValuationSubringCondition_6 → ModelValuationSubringCondition_7 → ModelValuationCondition
def ModelConditionCondition_79 : Prop := IndependentGeneratorDimensionData → ModelValuationSubringCondition_6 → ModelValuationSubringCondition_7 → ModelValuationCondition → ModelValuationCondition_2
def ModelConditionCondition_77 : Prop := IndependentGeneratorDimensionData → PerfectFieldResidueFieldCondition
def ModelConditionCondition_57 : Prop := IndependentGeneratorDimensionData → ModelValuationSubringCondition_6 → ModelValuationCondition → ModelValuationCondition_2 → PerfectFieldResidueFieldCondition → ModelCondition_11
def ModelConditionCondition_93 : Prop := IndependentGeneratorDimensionData → OrderTranscendentalCondition → StepSubmoduleSystemCondition → ValuationSubringSurjectiveCondition_4 → ValuationSubringOrderCondition_2 → ModelCondition_11 → SubalgebraValuationSubringCondition_6
def ArithmeticSmoothCurveCondition_41 : Prop := IndependentGeneratorDimensionData → StepSubmoduleSystemCondition → ValuationSubringSmoothCondition → ValuationSubringOrderCondition_2 → ValuationSubringIdealCondition_10
def GeneratorsConditionArithmetic_5 : Prop := IndependentGeneratorDimensionData → OrderTranscendentalCondition → SubalgebraToSubringCondition_2
def GeneratorsConditionArithmetic_2 : Prop := IndependentGeneratorDimensionData → ValuationSubringOrderCondition_2 → SubalgebraToSubringCondition_2 → ValuationSubringIdealCondition_9
def GeneratorsConditionArithmetic_4 : Prop := IndependentGeneratorDimensionData → IsLocalRingMonicCondition
def GeneratorsConditionArithmetic : Prop := IndependentGeneratorDimensionData → PerfectFieldTranscendentalCondition → StepSubmoduleSystemCondition → ValuationSubringOrderCondition_2 → OrderValuationSubringCondition_2
def GeneratorsConditionArithmetic_6 : Prop := IndependentGeneratorDimensionData → PerfectFieldTranscendentalCondition → IsLocalRingMonicCondition → OrderValuationSubringCondition_2 → ValuationSubringOrderCondition
def GeneratorsConditionArithmetic_3 : Prop := IndependentGeneratorDimensionData → generatorsCondition
def ArithmeticCondition_48 : Prop := IndependentGeneratorDimensionData → CardFilterCardCondition
def GenusConditionCondition_19 : Prop := IndependentGeneratorDimensionData → IsIntegralFunctionFieldCondition
def GenusConditionCondition_21 : Prop := IndependentGeneratorDimensionData → SchemeIsIntegralCondition_12
def GenusConditionCondition_24 : Prop := IndependentGeneratorDimensionData → PerfectFieldSmoothCurveCondition_6
def GenusConditionCondition_17 : Prop := IndependentGeneratorDimensionData → SmoothCurveValuationSubringCondition_3
def GenusConditionCondition_15 : Prop := IndependentGeneratorDimensionData → IdealEtaleCondition_2
def GenusConditionCondition_11 : Prop := IndependentGeneratorDimensionData → SubalgebraValuationSubringCondition_6 → CardFilterCardCondition → IsIntegralFunctionFieldCondition → SchemeIsIntegralCondition_12 → GenusCondition_11
def GenusConditionCondition_20 : Prop := IndependentGeneratorDimensionData → OrderTranscendentalCondition → ValuationSubringSmoothCondition → ValuationSubringOrderCondition_2 → CardFilterCardCondition → PerfectFieldSmoothCurveCondition_6 → SmoothCurveValuationSubringCondition_3 →
  IdealEtaleCondition_2 → GenusCondition_12
def GenusConditionCondition_12 : Prop := IndependentGeneratorDimensionData → OrderTranscendentalCondition → CardFilterCardCondition → PerfectFieldPairCondition_2
def GenusConditionCondition_13 : Prop := IndependentGeneratorDimensionData → OrderTranscendentalCondition → CardFilterCardCondition → PerfectFieldSmoothCurveCondition_4
def GenusConditionCondition_2 : Prop := IndependentGeneratorDimensionData → OrderTranscendentalCondition → CardFilterCardCondition → IterateClass
def GenusConditionCondition_23 : Prop := IndependentGeneratorDimensionData → PerfectFieldTranscendentalCondition → CardFilterCardCondition → PerfectFieldPairCondition_2 → PerfectFieldSmoothCurveCondition_4 → PerfectFieldPairCondition
def GenusConditionCondition_10 : Prop := IndependentGeneratorDimensionData → ValuationSubringIdealCondition_10 → ValuationSubringIdealCondition_9 → PerfectFieldTranscendentalCondition → ValuationSubringOrderCondition → CardFilterCardCondition → GenusCondition_11 →
  GenusCondition_12 → NumberFieldPairCondition_11
def GenusConditionCondition_22 : Prop := IndependentGeneratorDimensionData → StepSubmoduleSystemCondition → GenusCondition_12 → NumberFieldPairCondition_11 → NumberFieldFinrankCondition_77

structure QuotMonotoneConditionGradientData : Prop where
  dimensionInProof_90 : ArithmeticSmoothCurveCondition_25
  dimensionInProof_130 : ArithmeticSmoothCurveCondition_28
  dimensionInProof_177 : DerivativeConditionCondition
  dimensionInProof_162 : ArithmeticSmoothCurveCondition_24
  dimensionInProof_127 : ArithmeticSmoothCurveCondition_54
  dimensionInProof_173 : ArithmeticSmoothCurveCondition_72
  dimensionInProof_128 : ModelConditionCondition_80
  dimensionInProof_146 : ModelConditionCondition_58
  dimensionInProof_113 : ModelConditionCondition_27
  dimensionInProof_155 : ModelConditionCondition_79
  dimensionInProof_137 : ModelConditionCondition_77
  dimensionInProof_154 : ModelConditionCondition_57
  dimensionInProof_176 : ModelConditionCondition_93
  dimensionInProof_163 : ArithmeticSmoothCurveCondition_41
  dimensionInProof_172 : GeneratorsConditionArithmetic_5
  dimensionInProof_117 : GeneratorsConditionArithmetic_2
  dimensionInProof_153 : GeneratorsConditionArithmetic_4
  dimensionInProof_145 : GeneratorsConditionArithmetic
  dimensionInProof_170 : GeneratorsConditionArithmetic_6
  dimensionInProof_111 : GeneratorsConditionArithmetic_3
  arithmeticCondition_35 : ArithmeticCondition_48
  dimensionInProof_159 : GenusConditionCondition_19
  dimensionInProof_169 : GenusConditionCondition_21
  dimensionInProof_175 : GenusConditionCondition_24
  dimensionInProof_151 : GenusConditionCondition_17
  dimensionInProof_114 : GenusConditionCondition_15
  dimensionInProof_140 : GenusConditionCondition_11
  dimensionInProof_149 : GenusConditionCondition_20
  dimensionInProof_110 : GenusConditionCondition_12
  dimensionInProof_133 : GenusConditionCondition_13
  dimensionInProof_156 : GenusConditionCondition_2
  dimensionInProof_167 : GenusConditionCondition_23
  dimensionInProof_141 : GenusConditionCondition_10
  dimensionInProof_171 : GenusConditionCondition_22

structure TopFilterValuesRatFuncDimensionData : Prop where
  topFilter_2 : PerfectFieldPairCondition_2
  topFilter_5 : PerfectFieldSmoothCurveCondition_4
  values : IterateClass
  topFilter : PerfectFieldPairCondition
  topFilter_4 : NumberFieldPairCondition_11
  ratFunc_32 : NumberFieldFinrankCondition_77
  finrankBoundIffToSubring : generatorsCondition

theorem QuotMonotoneConditionGradientData.top (s : QuotMonotoneConditionGradientData) (b : IndependentGeneratorDimensionData) : TopFilterValuesRatFuncDimensionData :=
  have hDimensionIdentity_21 := s.dimensionInProof_90 b
  have hDimensionIdentity_10 := s.dimensionInProof_130 b hDimensionIdentity_21
  have hDimensionIdentity_14 := s.dimensionInProof_177 b hDimensionIdentity_21
  have hDimensionIdentity_5 := s.dimensionInProof_162 b
  have hDimensionIdentity_28 := s.dimensionInProof_127 b
  have hDimensionIdentity_12 := s.dimensionInProof_173 b hDimensionIdentity_21
  have hDimensionIdentity_7 := s.dimensionInProof_128 b
  have hDimensionIdentity_22 := s.dimensionInProof_146 b
  have hDimensionIdentity_24 := s.dimensionInProof_113 b hDimensionIdentity_7 hDimensionIdentity_22
  have hDimensionIdentity_27 := s.dimensionInProof_155 b hDimensionIdentity_7 hDimensionIdentity_22 hDimensionIdentity_24
  have hDimensionIdentity_23 := s.dimensionInProof_137 b
  have hDimensionIdentity_16 := s.dimensionInProof_154 b hDimensionIdentity_7 hDimensionIdentity_24 hDimensionIdentity_27 hDimensionIdentity_23
  have hDimensionIdentity_2 := s.dimensionInProof_176 b hDimensionIdentity_21 hDimensionIdentity_14 hDimensionIdentity_28 hDimensionIdentity_12 hDimensionIdentity_16
  have hDimensionIdentity_9 := s.dimensionInProof_163 b hDimensionIdentity_14 hDimensionIdentity_5 hDimensionIdentity_12
  have hDimensionIdentity_30 := s.dimensionInProof_172 b hDimensionIdentity_21
  have hDimensionIdentity := s.dimensionInProof_117 b hDimensionIdentity_12 hDimensionIdentity_30
  have hDimensionIdentity_13 := s.dimensionInProof_153 b
  have hDimensionIdentity_19 := s.dimensionInProof_145 b hDimensionIdentity_10 hDimensionIdentity_14 hDimensionIdentity_12
  have hDimensionIdentity_3 := s.dimensionInProof_170 b hDimensionIdentity_10 hDimensionIdentity_13 hDimensionIdentity_19
  have hDimensionIdentity_33 := s.dimensionInProof_111 b
  have hArithmeticConditionIdentity_33 := s.arithmeticCondition_35 b
  have hDimensionIdentity_26 := s.dimensionInProof_159 b
  have hDimensionIdentity_6 := s.dimensionInProof_169 b
  have hDimensionIdentity_8 := s.dimensionInProof_175 b
  have hDimensionIdentity_20 := s.dimensionInProof_151 b
  have hDimensionIdentity_17 := s.dimensionInProof_114 b
  have hDimensionIdentity_25 := s.dimensionInProof_140 b hDimensionIdentity_2 hArithmeticConditionIdentity_33 hDimensionIdentity_26 hDimensionIdentity_6
  have hDimensionIdentity_34 := s.dimensionInProof_149 b hDimensionIdentity_21 hDimensionIdentity_5 hDimensionIdentity_12 hArithmeticConditionIdentity_33 hDimensionIdentity_8 hDimensionIdentity_20 hDimensionIdentity_17
  have hDimensionIdentity_11 := s.dimensionInProof_110 b hDimensionIdentity_21 hArithmeticConditionIdentity_33
  have hDimensionIdentity_18 := s.dimensionInProof_133 b hDimensionIdentity_21 hArithmeticConditionIdentity_33
  have values' := s.dimensionInProof_156 b hDimensionIdentity_21 hArithmeticConditionIdentity_33
  have hDimensionIdentity_29 := s.dimensionInProof_167 b hDimensionIdentity_10 hArithmeticConditionIdentity_33 hDimensionIdentity_11 hDimensionIdentity_18
  have hDimensionIdentity_4 := s.dimensionInProof_141 b hDimensionIdentity_9 hDimensionIdentity hDimensionIdentity_10 hDimensionIdentity_3 hArithmeticConditionIdentity_33 hDimensionIdentity_25
    hDimensionIdentity_34
  have hDimensionIdentity_31 := s.dimensionInProof_171 b hDimensionIdentity_14 hDimensionIdentity_34 hDimensionIdentity_4
  ⟨hDimensionIdentity_11, hDimensionIdentity_18, values', hDimensionIdentity_29, hDimensionIdentity_4, hDimensionIdentity_31, hDimensionIdentity_33⟩

end Arithmetic.SmoothCurve
