import P.PointedCurveHeights.RootDifferenceHeights.RothCondition
import P.ArithmeticMiyaokaYau.NodalCharts.IsForm

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas

structure PowersChainRestrictData : Prop extends DomIntegralIdentityFinFaceData, BranchData_2 where
  openPartialHomeomorphEqTarget : PolynomialMvPolynomialCondition
  fieldInProof_3 : NumberFieldSmoothCurveCondition_9
  powers : ContainsSpecialLinearTopCondition
  chain : MvPolynomialReflMoveIntegerCases
  fieldInProof_5 : SubalgebraValuationSubringCondition_2
  restrictInProof_87 : SmoothCurvePointCondition_2
  fieldInProof_2 : IsAlgebraicSmoothCurveCondition
  restrictInProof_7 : MilnorWood.CoversAndRothBounds.NumberFieldLogHeightCondition_7

theorem submoduleSubfield_10 (s : BranchData) (b : DomIntegralIdentityFinFaceData) (h : MilnorWood.CoversAndRothBounds.NumberFieldLogHeightCondition_7) : PowersChainRestrictData :=
  ⟨b, s.top b, s.branchInProof_12 b (s.branchInProof_4 b), s.branchInProof_18 b, s.branchInProof_15 b, s.branchInProof_16 b, s.branchInProof_14 b (s.branchInProof_15 b),
    s.branchInProof_13 b, s.branchInProof_9 b, h⟩

def TangentConditionComplexCarrier : Prop := PowersChainRestrictData → PresentationDerivationCondition
def TangentCondition_6 : Prop := PowersChainRestrictData → DerivationConditionDerivation
def TangentCondition_4 : Prop := PowersChainRestrictData → DerivationConditionSnocCondition
def TangentSmoothEtaleChartCondition_2 : Prop := PowersChainRestrictData → DerivationConditionEquivCondition
def TangentSmoothEtaleChartCondition_3 : Prop := PowersChainRestrictData → PresentationDerivationCondition → DerivationConditionDerivation → DerivationConditionSnocCondition → DerivationConditionEquivCondition → PresentationDerivationCondition_2
def LiftQuotCondition : Prop := PowersChainRestrictData → MatrixMvPolynomialCondition_2
def TangentSmoothEtaleChartCondition_4 : Prop := PowersChainRestrictData → ComplexCarrier
def TangentSmoothEtaleChartCondition : Prop := PowersChainRestrictData → TangentImpl
def SmoothEtaleChartCondition_4 : Prop := PowersChainRestrictData → DerivationConditionIdealCondition
def SmoothEtaleChartCondition_6 : Prop := PowersChainRestrictData → PresentationDerivationCondition → SmoothEtaleChart
def ArithmeticSmoothCurveCondition_46 : Prop := PowersChainRestrictData → DerivationConditionFiniteType
def ArithmeticSmoothCurveCondition_9 : Prop := PowersChainRestrictData → PresentationDerivationCondition → NumberFieldIsDedekindDomainCondition
def ArithmeticSmoothCurveCondition_49 : Prop := PowersChainRestrictData → FiniteTypeQuasiFiniteCondition
def ArithmeticSmoothCurveCondition_17 : Prop := PowersChainRestrictData → MatrixMvPolynomialCondition_2 → FiniteTypeQuasiFiniteCondition → DerivationConditionCondition_6
def ArithmeticSmoothCurveCondition_21 : Prop := PowersChainRestrictData → IsDomainIsDiscreteValuationRing_2
def ArithmeticSmoothCurveCondition_57 : Prop := PowersChainRestrictData → UltrafilterSurjectiveCondition
def ArithmeticSmoothCurveCondition_61 : Prop := PowersChainRestrictData → MvPolynomialTotalDegreeCondition_32
def ArithmeticSmoothCurveCondition_68 : Prop := PowersChainRestrictData → IntermediateFieldFiniteDimensional_9
def ArithmeticSmoothCurveCondition_42 : Prop := PowersChainRestrictData → TranscendentalIsAlgebraicCondition
def ArithmeticSmoothCurveCondition_20 : Prop := PowersChainRestrictData → CharZeroIntermediateFieldCondition_33
def ArithmeticSmoothCurveCondition_30 : Prop := PowersChainRestrictData → IntermediateFieldFiniteDimensional_9 → TranscendentalIsAlgebraicCondition → CharZeroIntermediateFieldCondition_33 → TranscendentalFiniteDimensional_3
def ArithmeticSmoothCurveCondition_77 : Prop := PowersChainRestrictData → MvPolynomialTranscendentalCondition
def AvoidsCentersCondition_2 : Prop := PowersChainRestrictData → CoprimeCoeffConditionCondition
def AvoidsCentersLangConditionCondition_3 : Prop := PowersChainRestrictData → MvPolynomialTotalDegreeCondition_32 → TranscendentalIsAlgebraicCondition → TranscendentalFiniteDimensional_3 → MvPolynomialTranscendentalCondition → CoprimeCoeffConditionCondition →
  MvPolynomialFiniteTypeCondition
def AvoidsCentersLangConditionCondition : Prop := PowersChainRestrictData → FormKerGtLatticeFormData
def AvoidsCentersLangConditionCondition_2 : Prop := PowersChainRestrictData → IntermediateFieldModelCondition
def FilterConditionFreeRingCondition : Prop := PowersChainRestrictData → MvPolynomialTranscendentalCondition → FormKerGtLatticeFormData → IntermediateFieldModelCondition → CoeffFrameCondition
def AvoidsCentersCondition : Prop := PowersChainRestrictData → AvoidsCenters
def LangConditionAvoidsCentersCondition : Prop := PowersChainRestrictData → CharZeroIntermediateFieldCondition_9
def LangCondition : Prop := PowersChainRestrictData → CharZeroIntermediateFieldCondition_9 → NumberFieldPolynomialCondition
def AvoidsCentersCondition_6 : Prop := PowersChainRestrictData → UltrafilterSurjectiveCondition → MvPolynomialTotalDegreeCondition_32 → MvPolynomialFiniteTypeCondition → CoeffFrameCondition → AvoidsCenters → NumberFieldPolynomialCondition →
  FiniteTypeNumberFieldCondition
def ArithmeticSmoothCurveCondition_40 : Prop := PowersChainRestrictData → ValuationSubringNumberFieldCondition
def ArithmeticSmoothCurveCondition_65 : Prop := PowersChainRestrictData → UltrafilterSurjectiveCondition_2
def ArithmeticSmoothCurveCondition_80 : Prop := PowersChainRestrictData → IsStandardSmoothOfRelativeCondition
def ArithmeticSmoothCurveCondition_58 : Prop := PowersChainRestrictData → TranscendentalMeasurableCondition
def ArithmeticSmoothCurveCondition_45 : Prop := PowersChainRestrictData → MetricClosedBallCondition
def ArithmeticSmoothCurveCondition_34 : Prop := PowersChainRestrictData → TranscendentalMeasurableCondition → MetricClosedBallCondition → NNRealMeasurableSetCondition
def ArithmeticSmoothCurveCondition_36 : Prop := PowersChainRestrictData → AbsoluteValueTranscendentalCondition
def FilterConditionCondition : Prop := PowersChainRestrictData → DepMatrixCondition
def ArithmeticSmoothCurveCondition_76 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3
def ArithmeticSmoothCurveCondition_4 : Prop := PowersChainRestrictData → SchemeOpensCondition
def FilterConditionCondition_2 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → DerivationValuationCondition
def ArithmeticSmoothCurveCondition_69 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → DerivationValuationCondition → SchemeIsIntegralCondition_8
def ArithmeticSmoothCurveCondition_74 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → DerivationValuationCondition → SchemeOpensCondition → SchemeIsIntegralCondition_9
def ArithmeticConditionCondition_99 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → DerivationValuationCondition → SchemeOpensCondition → CharZeroAlgebraicClosureCondition
def ArithmeticConditionCondition_107 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → UltrafilterSurjectiveCondition → UltrafilterSurjectiveCondition_2 → SchemeIsIntegralCondition_9 → CharZeroAlgebraicClosureCondition → SchemeIsIntegralCondition_10
def PlaceConditionCondition : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → UniformBoundsAlgebraicNumbers
def ArithmeticConditionCondition_78 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → DerivationValuationCondition → SchemeOpensCondition → IsStandardSmoothOfRelativeCondition → SchemeIsIntegralCondition_10 → UniformBoundsAlgebraicNumbers → OpensFunctionFieldCondition_2
def ArithmeticCondition_58 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → DerivationValuationCondition → SubringMatrixCondition_2
def ArithmeticSmoothCurveCondition_18 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → DerivationValuationCondition → SmoothCurveSpecCondition
def ArithmeticSmoothCurveCondition_82 : Prop := PowersChainRestrictData → PerfectFieldSmoothCurveCondition_2
def ArithmeticSmoothCurveCondition_66 : Prop := PowersChainRestrictData → NumberFieldSmoothCurveCondition_37
def SmoothEtaleChartCondition_8 : Prop := PowersChainRestrictData → IsDomainIsDiscreteValuationRing_2 → SchemeSmoothOfRelativeDimension
def SmoothEtaleChartCondition_9 : Prop := PowersChainRestrictData → NumberFieldSmoothCurveCondition_35
def SubmoduleCoreCondition : Prop := PowersChainRestrictData → SmoothCurveSpecCondition → UltrafilterTendstoAtTopRepData
def SmoothEtaleChartCondition_7 : Prop := PowersChainRestrictData → ValuationSubringNumberFieldCondition → NNRealMeasurableSetCondition → AbsoluteValueTranscendentalCondition → DepMatrixCondition → NumberFieldSmoothCurveCondition_37 → UltrafilterTendstoAtTopRepData → NumberFieldSmoothCurveCondition_27
def SmoothEtaleChartCondition_3 : Prop := PowersChainRestrictData → NumberFieldSmoothCurveCondition_43
def SmoothEtaleChartCondition_2 : Prop := PowersChainRestrictData → SmoothEtaleChart → SchemeIsIntegralCondition_3 → NumberFieldSmoothCurveCondition_36
def TangentCondition_5 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → NumberFieldOrderReductionCondition
def TangentCondition_3 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → NumberFieldOrderReductionCondition → IsHomogeneousFilterCondition
def TangentCondition : Prop := PowersChainRestrictData → DerivationConditionFiniteType → IsHomogeneousFilterCondition → GenIndexLocRedData
def TangentProCondition : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → DerivationValuationCondition → SchemeOpensCondition → SubringMatrixCondition_2 → SmoothCurveSpecCondition → GeneratesIsAffineOpenCondition
def TangentCondition_2 : Prop := PowersChainRestrictData → ComplexCarrier → TangentImpl → SchemeIsIntegralCondition_3 → DerivationValuationCondition → SubringMatrixCondition_2 → PerfectFieldSmoothCurveCondition_2 → IsHomogeneousFilterCondition →
  GeneratesIsAffineOpenCondition → FunctionFieldCondition_6
def ArithmeticSmoothCurveCondition_78 : Prop := PowersChainRestrictData → MatrixMvPolynomialCondition_2 → SchemeIsIntegralCondition_3 → DerivationValuationCondition → SubringMatrixCondition_2 → NumberFieldOrderReductionCondition → IsHomogeneousFilterCondition → GeneratesIsAffineOpenCondition →
  FunctionFieldCondition_6 → IsAlgClosedSubfieldCondition
def IntegralPointsCondition_2 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → DerivationValuationCondition → SubringMatrixCondition_2 → SmoothCurveSpecCondition → NumberFieldOrderReductionCondition → GeneratesIsAffineOpenCondition → FunctionFieldCondition_6
  → MvPolynomialElimCondition
def SpecConditionCondition_7 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → DerivationValuationCondition → SubringMatrixCondition_2 → SmoothCurveSpecCondition → NumberFieldSmoothCurveCondition_37 → NumberFieldOrderReductionCondition →
  IsAlgClosedSubfieldCondition → MvPolynomialElimCondition → NumberFieldPointCondition_6
def SpecConditionCondition_6 : Prop := PowersChainRestrictData → DerivationConditionIdealCondition → IsHomogeneousFilterCondition → OpensSmoothOfRelativeDimension
def SpecConditionCondition_11 : Prop := PowersChainRestrictData → SchemeSmoothOfRelativeDimension → IsHomogeneousFilterCondition → OpensSmoothOfRelativeDimension → SpecCondition
def SpecConditionCondition : Prop := PowersChainRestrictData → SchemeOpensCondition → SubringMatrixCondition_2 → PerfectFieldSmoothCurveCondition_2 → GeneratesIsAffineOpenCondition → GeneratesTranscendentalCondition
def SpecConditionCondition_3 : Prop := PowersChainRestrictData → SchemeOpensCondition → SpecCondition → GeneratesTranscendentalCondition → BasicOpenCondition
def ArithmeticSmoothCurveCondition_52 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → MvPolynomialTermMonomialIhaCases
def ArithmeticSmoothCurveCondition_22 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → OpensLocalRingCondition
def ArithmeticSmoothCurveCondition_38 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → DerivationValuationCondition → SpecPointsConditionCondition
def ArithmeticSmoothCurveCondition_23 : Prop := PowersChainRestrictData → DerivationConditionCondition_6 → FiniteTypeNumberFieldCondition → IsStandardSmoothOfRelativeCondition → DerivationValuationCondition → SchemeOpensCondition → NumberFieldOrderReductionCondition →
  GeneratesIsAffineOpenCondition → FunctionFieldCondition_6 → BasicOpenCondition → NumberFieldFieldCondition_2
def ArithmeticSmoothCurveCondition_44 : Prop := PowersChainRestrictData → SchemeIsIntegralCondition_3 → DerivationValuationCondition → OpensFunctionFieldCondition_2 → SubringMatrixCondition_2 → SmoothCurveSpecCondition → NumberFieldOrderReductionCondition → GenIndexLocRedData →
  NumberFieldPointCondition_6 → MvPolynomialTermMonomialIhaCases → OpensLocalRingCondition → SpecPointsConditionCondition → NumberFieldFieldCondition_2 → NumberFieldPointCondition_7
def ArithmeticSmoothCurveCondition_35 : Prop := PowersChainRestrictData → NumberFieldSmoothCurveCondition_43 → NumberFieldSmoothCurveCondition_36 → NumberFieldOrderReductionCondition → MvPolynomialTermMonomialIhaCases → NumberFieldSmoothCurveCondition_42
def ArithmeticSmoothCurveCondition_43 : Prop := PowersChainRestrictData → NumberFieldSmoothCurveCondition_35 → NumberFieldSmoothCurveCondition_27 → NumberFieldPointCondition_7 → FunctionFieldCondition_3

structure BirationalData : Prop where
  restrictInProof_17 : TangentConditionComplexCarrier
  tangentCondition_6 : TangentCondition_6
  tangentCondition : TangentCondition_4
  restrictInProof_81 : TangentSmoothEtaleChartCondition_2
  restrictInProof_98 : TangentSmoothEtaleChartCondition_3
  restrictInProof_25 : LiftQuotCondition
  restrictInProof_35 : TangentSmoothEtaleChartCondition_4
  restrictInProof_75 : TangentSmoothEtaleChartCondition
  restrictInProof_16 : SmoothEtaleChartCondition_4
  restrictInProof_13 : SmoothEtaleChartCondition_6
  restrictInProof_34 : ArithmeticSmoothCurveCondition_46
  restrictInProof_99 : ArithmeticSmoothCurveCondition_9
  restrictInProof_88 : ArithmeticSmoothCurveCondition_49
  restrictInProof_67 : ArithmeticSmoothCurveCondition_17
  restrictInProof_97 : ArithmeticSmoothCurveCondition_21
  restrictInProof_52 : ArithmeticSmoothCurveCondition_57
  restrictInProof_57 : ArithmeticSmoothCurveCondition_61
  restrictInProof_65 : ArithmeticSmoothCurveCondition_68
  restrictInProof_94 : ArithmeticSmoothCurveCondition_42
  restrictInProof_38 : ArithmeticSmoothCurveCondition_20
  restrictInProof_95 : ArithmeticSmoothCurveCondition_30
  restrictInProof_27 : ArithmeticSmoothCurveCondition_77
  restrictInProof_50 : AvoidsCentersCondition_2
  restrictInProof_53 : AvoidsCentersLangConditionCondition_3
  restrictInProof_41 : AvoidsCentersLangConditionCondition
  restrictInProof_32 : AvoidsCentersLangConditionCondition_2
  restrictInProof_91 : FilterConditionFreeRingCondition
  clearS : AvoidsCentersCondition
  restrictInProof_28 : LangConditionAvoidsCentersCondition
  langCondition_14 : LangCondition
  restrictInProof_63 : AvoidsCentersCondition_6
  restrictInProof_76 : ArithmeticSmoothCurveCondition_40
  restrictInProof_90 : ArithmeticSmoothCurveCondition_65
  restrictInProof_56 : ArithmeticSmoothCurveCondition_80
  restrictInProof_30 : ArithmeticSmoothCurveCondition_58
  restrictInProof_72 : ArithmeticSmoothCurveCondition_45
  restrictInProof_61 : ArithmeticSmoothCurveCondition_34
  restrictInProof_40 : ArithmeticSmoothCurveCondition_36
  restrictInProof_79 : FilterConditionCondition
  restrictInProof_8 : ArithmeticSmoothCurveCondition_76
  restrictInProof_22 : ArithmeticSmoothCurveCondition_4
  restrictInProof_11 : FilterConditionCondition_2
  restrictInProof_39 : ArithmeticSmoothCurveCondition_69
  restrictInProof_93 : ArithmeticSmoothCurveCondition_74
  restrictInProof_83 : ArithmeticConditionCondition_99
  restrictInProof_59 : ArithmeticConditionCondition_107
  restrictInProof_49 : PlaceConditionCondition
  restrictInProof_89 : ArithmeticConditionCondition_78
  arithmeticCondition_24 : ArithmeticCondition_58
  restrictInProof_10 : ArithmeticSmoothCurveCondition_18
  restrictInProof_24 : ArithmeticSmoothCurveCondition_82
  restrictInProof_62 : ArithmeticSmoothCurveCondition_66
  restrictInProof_68 : SmoothEtaleChartCondition_8
  restrictInProof_80 : SmoothEtaleChartCondition_9
  restrictInProof_77 : SubmoduleCoreCondition
  restrictInProof_85 : SmoothEtaleChartCondition_7
  restrictInProof_69 : SmoothEtaleChartCondition_3
  restrictInProof_36 : SmoothEtaleChartCondition_2
  tangentCondition_5 : TangentCondition_5
  tangentCondition_2 : TangentCondition_3
  tangentCondition_3 : TangentCondition
  restrictInProof_31 : TangentProCondition
  tangentCondition_4 : TangentCondition_2
  restrictInProof_100 : ArithmeticSmoothCurveCondition_78
  restrictInProof_45 : IntegralPointsCondition_2
  restrictInProof_73 : SpecConditionCondition_7
  restrictInProof_101 : SpecConditionCondition_6
  restrictInProof_37 : SpecConditionCondition_11
  restrictInProof_51 : SpecConditionCondition
  restrictInProof_44 : SpecConditionCondition_3
  restrictInProof_43 : ArithmeticSmoothCurveCondition_52
  restrictInProof_46 : ArithmeticSmoothCurveCondition_22
  restrictInProof_86 : ArithmeticSmoothCurveCondition_38
  restrictInProof_84 : ArithmeticSmoothCurveCondition_23
  restrictInProof_74 : ArithmeticSmoothCurveCondition_44
  restrictInProof_54 : ArithmeticSmoothCurveCondition_35
  restrictInProof_42 : ArithmeticSmoothCurveCondition_43

structure EffectiveCaseTorsionCondition : Prop where
  restrictInProof_180 : FunctionFieldCondition_3
  restrictInProof_111 : SchemeIsIntegralCondition_8
  integralInProof_5 : PresentationDerivationCondition_2
  appIdentityFibreFlat : NumberFieldIsDedekindDomainCondition
  restrictInProof_147 : NumberFieldSmoothCurveCondition_42

theorem BirationalData.top (s : BirationalData) (b : PowersChainRestrictData) : EffectiveCaseTorsionCondition :=
  have hRestrict_25 := s.restrictInProof_17 b
  have hTangentConditionIdentity_4 := s.tangentCondition_6 b
  have hTangentConditionIdentity_2 := s.tangentCondition b
  have hRestrict_43 := s.restrictInProof_81 b
  have hRestrict_33 := s.restrictInProof_98 b hRestrict_25 hTangentConditionIdentity_4 hTangentConditionIdentity_2 hRestrict_43
  have hRestrict_38 := s.restrictInProof_25 b
  have rank' := s.restrictInProof_35 b
  have cInProof := s.restrictInProof_75 b
  have hRestrict_35 := s.restrictInProof_16 b
  have hRestrict_2 := s.restrictInProof_13 b hRestrict_25
  have hRestrict_45 := s.restrictInProof_34 b
  have hRestrict_27 := s.restrictInProof_99 b hRestrict_25
  have hRestrict_5 := s.restrictInProof_88 b
  have hRestrict_40 := s.restrictInProof_67 b hRestrict_38 hRestrict_5
  have hRestrict_22 := s.restrictInProof_97 b
  have hRestrict_31 := s.restrictInProof_52 b
  have hRestrict_42 := s.restrictInProof_57 b
  have hRestrict_44 := s.restrictInProof_65 b
  have hRestrict_17 := s.restrictInProof_94 b
  have hRestrict_19 := s.restrictInProof_38 b
  have hRestrict_21 := s.restrictInProof_95 b hRestrict_44 hRestrict_17 hRestrict_19
  have hRestrict_39 := s.restrictInProof_27 b
  have relation' := s.restrictInProof_50 b
  have hRelationIdentity := s.restrictInProof_53 b hRestrict_42 hRestrict_17 hRestrict_21 hRestrict_39 relation'
  have hRestrict_8 := s.restrictInProof_41 b
  have embed' := s.restrictInProof_32 b
  have hEmbedIdentity_2 := s.restrictInProof_91 b hRestrict_39 hRestrict_8 embed'
  have hClearSIdentity := s.clearS b
  have hRestrict_26 := s.restrictInProof_28 b
  have hLangConditionIdentity := s.langCondition_14 b hRestrict_26
  have hRestrict := s.restrictInProof_63 b hRestrict_31 hRestrict_42 hRelationIdentity hEmbedIdentity_2 hClearSIdentity hLangConditionIdentity
  have hRestrict_29 := s.restrictInProof_76 b
  have hRestrict_24 := s.restrictInProof_90 b
  have hRestrict_12 := s.restrictInProof_56 b
  have hRestrict_48 := s.restrictInProof_30 b
  have hRestrict_49 := s.restrictInProof_72 b
  have hRestrict_11 := s.restrictInProof_61 b hRestrict_48 hRestrict_49
  have hRestrict_32 := s.restrictInProof_40 b
  have compare' := s.restrictInProof_79 b
  have hStalk := s.restrictInProof_8 b
  have hRestrict_14 := s.restrictInProof_22 b
  have hStalk_2 := s.restrictInProof_11 b hStalk
  have hRestrict_23 := s.restrictInProof_39 b hStalk hStalk_2
  have hRestrict_6 := s.restrictInProof_93 b hStalk hStalk_2 hRestrict_14
  have hRestrict_28 := s.restrictInProof_83 b hStalk hStalk_2 hRestrict_14
  have hRestrict_41 := s.restrictInProof_59 b hStalk hRestrict_31 hRestrict_24 hRestrict_6 hRestrict_28
  have product' := s.restrictInProof_49 b hStalk
  have hProductIdentity_3 := s.restrictInProof_89 b hStalk hStalk_2 hRestrict_14 hRestrict_12 hRestrict_41 product'
  have restrict' := s.arithmeticCondition_24 b hStalk hStalk_2
  have hRestrict_9 := s.restrictInProof_10 b hStalk hStalk_2
  have hRestrict_3 := s.restrictInProof_24 b
  have hRestrict_47 := s.restrictInProof_62 b
  have hRestrict_10 := s.restrictInProof_68 b hRestrict_22
  have hRestrict_4 := s.restrictInProof_80 b
  have mulGt_8 := s.restrictInProof_77 b hRestrict_9
  have hCompareIdentity := s.restrictInProof_85 b hRestrict_29 hRestrict_11 hRestrict_32 compare' hRestrict_47 mulGt_8
  have hRestrict_46 := s.restrictInProof_69 b
  have hRestrict_18 := s.restrictInProof_36 b hRestrict_2 hStalk
  have hTangentConditionIdentity_3 := s.tangentCondition_5 b hStalk
  have hTangentConditionIdentity := s.tangentCondition_2 b hStalk hTangentConditionIdentity_3
  have atlas' := s.tangentCondition_3 b hRestrict_45 hTangentConditionIdentity
  have hRestrictIdentity_3 := s.restrictInProof_31 b hStalk hStalk_2 hRestrict_14 restrict' hRestrict_9
  have hRankIdentity := s.tangentCondition_4 b rank' cInProof hStalk hStalk_2 restrict' hRestrict_3 hTangentConditionIdentity
    hRestrictIdentity_3
  have hRestrictIdentity_5 := s.restrictInProof_100 b hRestrict_38 hStalk hStalk_2 restrict' hTangentConditionIdentity_3 hTangentConditionIdentity hRestrictIdentity_3
    hRankIdentity
  have hRestrictIdentity := s.restrictInProof_45 b hStalk hStalk_2 restrict' hRestrict_9 hTangentConditionIdentity_3 hRestrictIdentity_3 hRankIdentity
  have hRestrictIdentity_2 := s.restrictInProof_73 b hStalk hStalk_2 restrict' hRestrict_9 hRestrict_47 hTangentConditionIdentity_3
    hRestrictIdentity_5 hRestrictIdentity
  have hRestrict_16 := s.restrictInProof_101 b hRestrict_35 hTangentConditionIdentity
  have hRestrict_7 := s.restrictInProof_37 b hRestrict_10 hTangentConditionIdentity hRestrict_16
  have hRestrictIdentity_6 := s.restrictInProof_51 b hRestrict_14 restrict' hRestrict_3 hRestrictIdentity_3
  have hRestrict_30 := s.restrictInProof_44 b hRestrict_14 hRestrict_7 hRestrictIdentity_6
  have hRestrict_34 := s.restrictInProof_43 b hStalk
  have hRestrict_36 := s.restrictInProof_46 b hStalk
  have hRestrict_13 := s.restrictInProof_86 b hStalk hStalk_2
  have hRestrict_20 := s.restrictInProof_84 b hRestrict_40 hRestrict hRestrict_12 hStalk_2 hRestrict_14 hTangentConditionIdentity_3 hRestrictIdentity_3
    hRankIdentity hRestrict_30
  have hRestrictIdentity_4 := s.restrictInProof_74 b hStalk hStalk_2 hProductIdentity_3 restrict' hRestrict_9 hTangentConditionIdentity_3 atlas'
    hRestrictIdentity_2 hRestrict_34 hRestrict_36 hRestrict_13 hRestrict_20
  have hRestrict_15 := s.restrictInProof_54 b hRestrict_46 hRestrict_18 hTangentConditionIdentity_3 hRestrict_34
  have hRestrict_37 := s.restrictInProof_42 b hRestrict_4 hCompareIdentity hRestrictIdentity_4
  ⟨hRestrict_37, hRestrict_23, hRestrict_33, hRestrict_27, hRestrict_15⟩

end Arithmetic.SmoothCurve.NodalFamilyLemmas
