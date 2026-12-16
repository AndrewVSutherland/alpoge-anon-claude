import P.PointedCurveHeights.NodalFamilyLemmas.Specialises

namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open NodalFamilyLemmas

structure DualDualConditionExpansionData : Prop extends PowersChainRestrictData where
  restrictInProof_164 : NodalFamilyLemmas.PresentationDerivationCondition
  restrictInProof_144 : NodalFamilyLemmas.DerivationConditionDerivation
  restrictInProof_156 : NodalFamilyLemmas.DerivationConditionSnocCondition
  restrictInProof_151 : NodalFamilyLemmas.DerivationConditionEquivCondition
  restrictInProof_175 : PresentationDerivationCondition_2
  restrictInProof_165 : NodalFamilyLemmas.MatrixMvPolynomialCondition_2
  complexCarrier_3 : NodalFamilyLemmas.ComplexCarrier
  tangentInProof_6 : NodalFamilyLemmas.TangentImpl
  restrictInProof_158 : NodalFamilyLemmas.DerivationConditionIdealCondition
  smoothEtaleChart_3 : NodalFamilyLemmas.SmoothEtaleChart
  restrictInProof_137 : NodalFamilyLemmas.DerivationConditionFiniteType
  restrictInProof_161 : NumberFieldIsDedekindDomainCondition
  restrictInProof_170 : NodalFamilyLemmas.FiniteTypeQuasiFiniteCondition
  restrictInProof_9 : NodalFamilyLemmas.DerivationConditionCondition_6
  restrictInProof_162 : NodalFamilyLemmas.IsDomainIsDiscreteValuationRing_2
  restrictInProof_19 : NodalFamilyLemmas.UltrafilterSurjectiveCondition
  restrictInProof_23 : NodalFamilyLemmas.MvPolynomialTotalDegreeCondition_32
  restrictInProof_159 : NodalFamilyLemmas.IntermediateFieldFiniteDimensional_9
  restrictInProof_58 : NodalFamilyLemmas.TranscendentalIsAlgebraicCondition
  restrictInProof_179 : NodalFamilyLemmas.CharZeroIntermediateFieldCondition_33
  restrictInProof_116 : NodalFamilyLemmas.TranscendentalFiniteDimensional_3
  restrictInProof_14 : NodalFamilyLemmas.MvPolynomialTranscendentalCondition
  restrictInProof_26 : NodalFamilyLemmas.CoprimeCoeffConditionCondition
  restrictInProof_126 : NodalFamilyLemmas.MvPolynomialFiniteTypeCondition
  restrictInProof_148 : NodalFamilyLemmas.FormKerGtLatticeFormData
  restrictInProof_140 : NodalFamilyLemmas.IntermediateFieldModelCondition
  restrictInProof_154 : NodalFamilyLemmas.CoeffFrameCondition
  avoidsCenters_3 : NodalFamilyLemmas.AvoidsCenters
  restrictInProof_173 : NodalFamilyLemmas.CharZeroIntermediateFieldCondition_9
  restrictInProof_124 : NodalFamilyLemmas.NumberFieldPolynomialCondition
  restrictInProof_146 : NodalFamilyLemmas.FiniteTypeNumberFieldCondition
  restrictInProof_21 : NodalFamilyLemmas.ValuationSubringNumberFieldCondition
  restrictInProof_20 : NodalFamilyLemmas.UltrafilterSurjectiveCondition_2
  restrictInProof_113 : NodalFamilyLemmas.IsStandardSmoothOfRelativeCondition
  restrictInProof_136 : NodalFamilyLemmas.TranscendentalMeasurableCondition
  restrictInProof_106 : NodalFamilyLemmas.MetricClosedBallCondition
  restrictInProof_166 : NodalFamilyLemmas.NNRealMeasurableSetCondition
  restrictInProof_172 : NodalFamilyLemmas.AbsoluteValueTranscendentalCondition
  restrictInProof_12 : NodalFamilyLemmas.DepMatrixCondition
  restrictInProof_2 : NodalFamilyLemmas.SchemeIsIntegralCondition_3
  restrictInProof_3 : NodalFamilyLemmas.SchemeOpensCondition
  restrictInProof : NodalFamilyLemmas.DerivationValuationCondition
  restrictInProof_60 : SchemeIsIntegralCondition_8
  restrictInProof_104 : NodalFamilyLemmas.SchemeIsIntegralCondition_9
  restrictInProof_143 : NodalFamilyLemmas.CharZeroAlgebraicClosureCondition
  restrictInProof_157 : NodalFamilyLemmas.SchemeIsIntegralCondition_10
  restrictInProof_171 : NodalFamilyLemmas.UniformBoundsAlgebraicNumbers
  restrictInProof_55 : NodalFamilyLemmas.OpensFunctionFieldCondition_2
  restrictInProof_6 : NodalFamilyLemmas.SubringMatrixCondition_2
  restrictInProof_5 : NodalFamilyLemmas.SmoothCurveSpecCondition
  restrictInProof_150 : NodalFamilyLemmas.PerfectFieldSmoothCurveCondition_2
  restrictInProof_110 : NodalFamilyLemmas.NumberFieldSmoothCurveCondition_37
  restrictInProof_160 : NodalFamilyLemmas.SchemeSmoothOfRelativeDimension
  restrictInProof_167 : NodalFamilyLemmas.NumberFieldSmoothCurveCondition_35
  tNeAlgebraMap_2 : NodalFamilyLemmas.UltrafilterTendstoAtTopRepData
  restrictInProof_177 : NodalFamilyLemmas.NumberFieldSmoothCurveCondition_27
  restrictInProof_163 : NodalFamilyLemmas.NumberFieldSmoothCurveCondition_43
  restrictInProof_168 : NodalFamilyLemmas.NumberFieldSmoothCurveCondition_36
  restrictInProof_4 : NodalFamilyLemmas.NumberFieldOrderReductionCondition
  restrictInProof_15 : NodalFamilyLemmas.IsHomogeneousFilterCondition
  restrictInProof_71 : NodalFamilyLemmas.GenIndexLocRedData
  restrictInProof_18 : NodalFamilyLemmas.GeneratesIsAffineOpenCondition
  restrictInProof_33 : NodalFamilyLemmas.FunctionFieldCondition_6
  restrictInProof_141 : NodalFamilyLemmas.IsAlgClosedSubfieldCondition
  restrictInProof_119 : NodalFamilyLemmas.MvPolynomialElimCondition
  restrictInProof_82 : NodalFamilyLemmas.NumberFieldPointCondition_6
  restrictInProof_155 : NodalFamilyLemmas.OpensSmoothOfRelativeDimension
  specCondition : NodalFamilyLemmas.SpecCondition
  restrictInProof_149 : NodalFamilyLemmas.GeneratesTranscendentalCondition
  restrictInProof_152 : NodalFamilyLemmas.BasicOpenCondition
  restrictInProof_138 : NodalFamilyLemmas.MvPolynomialTermMonomialIhaCases
  restrictInProof_47 : NodalFamilyLemmas.OpensLocalRingCondition
  restrictInProof_64 : NodalFamilyLemmas.SpecPointsConditionCondition
  restrictInProof_153 : NodalFamilyLemmas.NumberFieldFieldCondition_2
  restrictInProof_178 : NodalFamilyLemmas.NumberFieldPointCondition_7
  restrictInProof_176 : NumberFieldSmoothCurveCondition_42
  restrictInProof_169 : FunctionFieldCondition_3

theorem locInProof_2 (s : NodalFamilyLemmas.BirationalData) (b : PowersChainRestrictData) : DualDualConditionExpansionData :=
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
  ⟨b, hRestrict_25, hTangentConditionIdentity_4, hTangentConditionIdentity_2, hRestrict_43, hRestrict_33, hRestrict_38, rank', cInProof, hRestrict_35,
    hRestrict_2, hRestrict_45, hRestrict_27, hRestrict_5, hRestrict_40, hRestrict_22, hRestrict_31, hRestrict_42,
    hRestrict_44, hRestrict_17, hRestrict_19, hRestrict_21, hRestrict_39, relation', hRelationIdentity, hRestrict_8,
    embed', hEmbedIdentity_2, hClearSIdentity, hRestrict_26, hLangConditionIdentity, hRestrict, hRestrict_29, hRestrict_24, hRestrict_12, hRestrict_48,
    hRestrict_49, hRestrict_11, hRestrict_32, compare', hStalk, hRestrict_14, hStalk_2, hRestrict_23, hRestrict_6,
    hRestrict_28, hRestrict_41, product', hProductIdentity_3, restrict', hRestrict_9, hRestrict_3, hRestrict_47,
    hRestrict_10, hRestrict_4, mulGt_8, hCompareIdentity, hRestrict_46, hRestrict_18, hTangentConditionIdentity_3, hTangentConditionIdentity,
    atlas', hRestrictIdentity_3, hRankIdentity, hRestrictIdentity_5, hRestrictIdentity, hRestrictIdentity_2, hRestrict_16, hRestrict_7, hRestrictIdentity_6,
    hRestrict_30, hRestrict_34, hRestrict_36, hRestrict_13, hRestrict_20, hRestrictIdentity_4, hRestrict_15, hRestrict_37⟩

def ArithmeticSmoothCurveCondition_37 : Prop := DualDualConditionExpansionData → OpensConditionCondition_5
def ArithmeticSmoothCurveCondition_63 : Prop := DualDualConditionExpansionData → OpensConditionCondition_4
def ArithmeticSmoothCurveCondition_81 : Prop := DualDualConditionExpansionData → SurjectiveConditionSpecCondition
def GroundAvoidsCentersCondition_3 : Prop := DualDualConditionExpansionData → MonomialOrderBasisCondition
def ArithmeticSmoothCurveCondition_51 : Prop := DualDualConditionExpansionData → SpecSpecCondition
def SpecConditionCondition_5 : Prop := DualDualConditionExpansionData → OpensConditionCondition_5 → OpensConditionCondition_4 → SurjectiveConditionSpecCondition → MonomialOrderBasisCondition → SpecSpecCondition → EtaleCoordinatesUltrafilterCondition
def SpecConditionCondition_4 : Prop := DualDualConditionExpansionData → MonomialOrderBasisCondition → ValuationSubringAlgebraMapCondition_17
def SpecConditionCondition_2 : Prop := DualDualConditionExpansionData → CharZeroSpecCondition
def SpecConditionCondition_12 : Prop := DualDualConditionExpansionData → InjectivePointCondition
def DistConditionCondition_2 : Prop := DualDualConditionExpansionData → SupportMonomialCondition
def SpecConditionCondition_8 : Prop := DualDualConditionExpansionData → CharZeroSpecCondition → InjectivePointCondition → SupportMonomialCondition → SpecCondition_3
def SpecConditionCondition_10 : Prop := DualDualConditionExpansionData → CharZeroIsAlgClosedCondition_83
def SpecConditionCondition_9 : Prop := DualDualConditionExpansionData → CharZeroIsAlgClosedCondition_83 → SubfieldCountableCondition_4
def SpecConditionArithmeticCondition : Prop := DualDualConditionExpansionData → ValuationSubringAlgebraMapCondition_17 → SpecCondition_3 → SubfieldCountableCondition_4 → IsAlgClosedCondition_5
def ArithmeticConditionCondition_89 : Prop := DualDualConditionExpansionData → ValuationSubringAlgebraMapCondition_17 → IsAlgClosedCondition_5 → ArithmeticSmoothCurveCondition_60
def ArithmeticConditionCondition_112 : Prop := DualDualConditionExpansionData → EtaleCoordinatesUltrafilterCondition → ArithmeticSmoothCurveCondition_60 → EtaleCoordinatesBasicOpenCondition
def ArithmeticConditionCondition_70 : Prop := DualDualConditionExpansionData → EtaleCoordinatesBasicOpenCondition → ArithmeticSmoothCurveCondition_47
def CellConditionSystemCondition_2 : Prop := DualDualConditionExpansionData → ValuationSubringAlgebraMapCondition_17 → InjectivePointCondition → ArithmeticSmoothCurveCondition_47 → ArithmeticCondition_68
def ArithmeticSmoothCurveCondition_33 : Prop := DualDualConditionExpansionData → CharZeroMvPolynomialCondition_16
def ArithmeticSmoothCurveCondition_32 : Prop := DualDualConditionExpansionData → ValuationBoundLocalRingCondition
def ArithmeticSmoothCurveCondition_59 : Prop := DualDualConditionExpansionData → CharZeroMvPolynomialCondition_16 → ValuationBoundLocalRingCondition → EtaleCoordinatesRangeCondition
def ArithmeticSmoothCurveCondition_12 : Prop := DualDualConditionExpansionData → ValuationBoundLocalRingCondition → EtaleCoordinatesRangeCondition → OpensIsAffineOpenCondition
def OpensConditionCondition_3 : Prop := DualDualConditionExpansionData → SchemeIsIntegralCondition_11
def OpensConditionCondition : Prop := DualDualConditionExpansionData → SchemeIsIntegralCondition_11 → OpensIsAffineOpenCondition_3
def OpensConditionArithmeticCondition_2 : Prop := DualDualConditionExpansionData → TranscendentalCardCondition
def OpensConditionArithmeticCondition : Prop := DualDualConditionExpansionData → SubmoduleConditionMatrixCondition_2
def OpensConditionArithmeticCondition_3 : Prop := DualDualConditionExpansionData → TranscendentalCardCondition → SubmoduleConditionMatrixCondition_2 → NumberFieldSmoothCurveCondition_48
def OpensConditionArithmeticCondition_6 : Prop := DualDualConditionExpansionData → OpensInsertCondition
def OpensConditionArithmeticCondition_4 : Prop := DualDualConditionExpansionData → OpensCondition_5
def OpensConditionArithmeticCondition_5 : Prop := DualDualConditionExpansionData → ValuationBoundLocalRingCondition → OpensIsAffineOpenCondition → OpensInsertCondition → OpensCondition_5 → OpensIsAffineOpenCondition_2
def ArithmeticConditionCondition_102 : Prop := DualDualConditionExpansionData → ArithmeticCondition_68 → ValuationBoundLocalRingCondition → OpensIsAffineOpenCondition_3 → OpensIsAffineOpenCondition_2 → ValuationBoundPointsCondition
def ArithmeticSmoothCurveCondition_16 : Prop := DualDualConditionExpansionData → NumberFieldSmoothCurveCondition_48 → ValuationBoundPointsCondition → FunctionFieldCondition_5

structure BirationalData : Prop where
  restrictInProof_115 : ArithmeticSmoothCurveCondition_37
  restrictInProof_125 : ArithmeticSmoothCurveCondition_63
  restrictInProof_122 : ArithmeticSmoothCurveCondition_81
  restrictInProof_114 : GroundAvoidsCentersCondition_3
  restrictInProof_134 : ArithmeticSmoothCurveCondition_51
  restrictInProof_135 : SpecConditionCondition_5
  restrictInProof_127 : SpecConditionCondition_4
  restrictInProof_112 : SpecConditionCondition_2
  restrictInProof_123 : SpecConditionCondition_12
  matrixInProof_386 : DistConditionCondition_2
  restrictInProof_139 : SpecConditionCondition_8
  restrictInProof_142 : SpecConditionCondition_10
  restrictInProof_131 : SpecConditionCondition_9
  restrictInProof_120 : SpecConditionArithmeticCondition
  restrictInProof_105 : ArithmeticConditionCondition_89
  restrictInProof_107 : ArithmeticConditionCondition_112
  restrictInProof_109 : ArithmeticConditionCondition_70
  restrictInProof_117 : CellConditionSystemCondition_2
  restrictInProof_48 : ArithmeticSmoothCurveCondition_33
  restrictInProof_92 : ArithmeticSmoothCurveCondition_32
  restrictInProof_66 : ArithmeticSmoothCurveCondition_59
  restrictInProof_78 : ArithmeticSmoothCurveCondition_12
  restrictInProof_103 : OpensConditionCondition_3
  restrictInProof_133 : OpensConditionCondition
  restrictInProof_129 : OpensConditionArithmeticCondition_2
  restrictInProof_130 : OpensConditionArithmeticCondition
  restrictInProof_118 : OpensConditionArithmeticCondition_3
  restrictInProof_96 : OpensConditionArithmeticCondition_6
  restrictInProof_128 : OpensConditionArithmeticCondition_4
  restrictInProof_102 : OpensConditionArithmeticCondition_5
  restrictInProof_108 : ArithmeticConditionCondition_102
  restrictInProof_132 : ArithmeticSmoothCurveCondition_16

theorem BirationalData.top (s : BirationalData) (b : DualDualConditionExpansionData) : FunctionFieldCondition_5 :=
  have hRestrictIdentity_32 := s.restrictInProof_115 b
  have hRestrictIdentity_10 := s.restrictInProof_125 b
  have hRestrictIdentity_33 := s.restrictInProof_122 b
  have mulIdentity_776 := s.restrictInProof_114 b
  have hRestrictIdentity_26 := s.restrictInProof_134 b
  have hMulIdentityIdentity_9 := s.restrictInProof_135 b hRestrictIdentity_32 hRestrictIdentity_10 hRestrictIdentity_33 mulIdentity_776 hRestrictIdentity_26
  have hMulIdentityIdentity_14 := s.restrictInProof_127 b mulIdentity_776
  have hRestrictIdentity_7 := s.restrictInProof_112 b
  have hRestrictIdentity_25 := s.restrictInProof_123 b
  have hPointsIdentity := s.matrixInProof_386 b
  have hRestrictIdentity_23 := s.restrictInProof_139 b hRestrictIdentity_7 hRestrictIdentity_25 hPointsIdentity
  have hRestrictIdentity_15 := s.restrictInProof_142 b
  have hRestrictIdentity_11 := s.restrictInProof_131 b hRestrictIdentity_15
  have hRestrictIdentity_13 := s.restrictInProof_120 b hMulIdentityIdentity_14 hRestrictIdentity_23 hRestrictIdentity_11
  have hRestrictIdentity_24 := s.restrictInProof_105 b hMulIdentityIdentity_14 hRestrictIdentity_13
  have hRestrictIdentity_8 := s.restrictInProof_107 b hMulIdentityIdentity_9 hRestrictIdentity_24
  have hRestrictIdentity_18 := s.restrictInProof_109 b hRestrictIdentity_8
  have hRestrictIdentity_28 := s.restrictInProof_117 b hMulIdentityIdentity_14 hRestrictIdentity_25 hRestrictIdentity_18
  have hRestrictIdentity_21 := s.restrictInProof_48 b
  have hRestrictIdentity_17 := s.restrictInProof_92 b
  have hRestrictIdentity_20 := s.restrictInProof_66 b hRestrictIdentity_21 hRestrictIdentity_17
  have refine' := s.restrictInProof_78 b hRestrictIdentity_17 hRestrictIdentity_20
  have hRestrictIdentity_27 := s.restrictInProof_103 b
  have hRestrictIdentity_30 := s.restrictInProof_133 b hRestrictIdentity_27
  have hRestrictIdentity_29 := s.restrictInProof_129 b
  have hRestrictIdentity_16 := s.restrictInProof_130 b
  have hRestrictIdentity_9 := s.restrictInProof_118 b hRestrictIdentity_29 hRestrictIdentity_16
  have hRestrictIdentity_22 := s.restrictInProof_96 b
  have hRestrictIdentity_14 := s.restrictInProof_128 b
  have hRefineIdentity := s.restrictInProof_102 b hRestrictIdentity_17 refine' hRestrictIdentity_22 hRestrictIdentity_14
  have hRestrictIdentity_19 := s.restrictInProof_108 b hRestrictIdentity_28 hRestrictIdentity_17 hRestrictIdentity_30 hRefineIdentity
  have hRestrictIdentity_31 := s.restrictInProof_132 b hRestrictIdentity_9 hRestrictIdentity_19
  hRestrictIdentity_31

end Arithmetic.SmoothCurve.FamilyHeightBounds
