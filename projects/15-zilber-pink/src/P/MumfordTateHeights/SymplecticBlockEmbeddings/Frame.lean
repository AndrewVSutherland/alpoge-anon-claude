import P.MumfordTateHeights.SymplecticBlockEmbeddings.LieToR

namespace SiegelModularVarieties.MumfordTateBounds

structure SubmoduleMatrixFrameData : Prop where
  hA1 : ThetaFunctions.submoduleMatrix_10
  hA2 : ThetaFunctions.submoduleMatrix_4
  hA3 : ThetaFunctions.submoduleMatrix_4 → ThetaFunctions.BallEncardCondition
  frameInProof_4 : ThetaFunctions.BallSigCondition
  hMap_10 : ThetaFunctions.BallSigCondition → ThetaFunctions.BallDifferentiableOnCondition
  hB1 : ThetaFunctions.B1Impl
  hB2 : ThetaFunctions.B2Impl
  frameInProof_3 : ThetaFunctions.MatrixDetCondition
  frameInProof_8 : ThetaFunctions.MvPowerSeriesMonomialCondition
  hMap_12 : ThetaFunctions.B1Impl → ThetaFunctions.B2Impl → ThetaFunctions.MatrixDetCondition → ThetaFunctions.MvPowerSeriesMonomialCondition → ThetaFunctions.IntermediateFieldFiniteDimensional_3
  hC0Impl : ThetaFunctions.addSubgroupToAffine
  hcomapImpl : ThetaFunctions.MvPolynomialAlgebraicNumbers
  submoduleMatrix_60 : ThetaFunctions.submoduleMatrix_10 → ThetaFunctions.MatrixIntermediateFieldCondition
  hMap_19 : ThetaFunctions.addSubgroupToAffine → ThetaFunctions.MatrixIntermediateFieldCondition → ThetaFunctions.MatrixIntermediateFieldCondition_3
  frameInProof_28 : ThetaFunctions.AddSubgroupCardCondition
  submoduleMatrix_8 : ThetaFunctions.submoduleMatrix_10 → ThetaFunctions.BallEncardCondition → ThetaFunctions.IntermediateFieldFiniteDimensional_3 → ThetaFunctions.MvPolynomialAlgebraicNumbers → ThetaFunctions.MatrixIntermediateFieldCondition → ThetaFunctions.MatrixIntermediateFieldCondition_3 → ThetaFunctions.AddSubgroupCardCondition → ThetaFunctions.C2Impl
  hC3 : ThetaFunctions.fEqFinrank
  submoduleMatrix_21 : ThetaFunctions.submoduleMatrix_10 → ThetaFunctions.BallDifferentiableOnCondition → ThetaFunctions.logHeightDistinct
  submoduleMatrix_28 : ThetaFunctions.submoduleMatrix_10 → ThetaFunctions.matrixLeSubmodule
  submoduleMatrix_142 : ThetaFunctions.submoduleMatrix_10 → ThetaFunctions.C2Impl → ThetaFunctions.fEqFinrank → ThetaFunctions.logHeightDistinct → ThetaFunctions.matrixLeSubmodule → ThetaFunctions.MatrixIntermediateFieldCondition_9
  hD0 : ThetaFunctions.submoduleMatrix_10 → ThetaFunctions.D0Impl
  frameInProof_9 : ThetaFunctions.MatrixIntermediateFieldCondition_2
  frameInProof_25 : ThetaFunctions.MatrixSubringIdentityCondition
  hR1 : ThetaFunctions.R1Impl
  hZ1 : ThetaFunctions.SubmoduleMatrixCondition_2
  hZ2 : ThetaFunctions.R1Impl → ThetaFunctions.SubmoduleMatrixCondition_2 → ThetaFunctions.DerivationMvPowerSeriesCondition
  hK0 : ThetaFunctions.R1Impl → ThetaFunctions.submoduleMatrix_5
  frameInProof_75 : ThetaFunctions.LieSubalgebraMatrixCondition
  hE1 : ThetaFunctions.E1Impl
  hE2Impl : ThetaFunctions.MatrixSubringIdentityCondition → ThetaFunctions.R1Impl → ThetaFunctions.AlgebraicNumbersCondition
  hMap_3 : ThetaFunctions.MatrixIntermediateFieldCondition_9 → ThetaFunctions.MatrixSubringIdentityCondition → ThetaFunctions.E3
  hMap_7 : ThetaFunctions.MatrixSubringIdentityCondition → ThetaFunctions.R1Impl → ThetaFunctions.E1Impl → ThetaFunctions.SubPairwiseCondition
  fullCondition : ThetaFunctions.addSubgroupToAffine → ThetaFunctions.SubmoduleMatrixCondition_2 → ThetaFunctions.DerivationMvPowerSeriesCondition → ThetaFunctions.LieSubalgebraMatrixCondition → ThetaFunctions.AlgebraicNumbersCondition → ThetaFunctions.E3 → ThetaFunctions.SubPairwiseCondition → ThetaFunctions.FullCondition
  hF0 : ThetaFunctions.subfieldInProof_4
  hF1Impl : ThetaFunctions.MvPolynomialAlgebraicNumbers → ThetaFunctions.hcoordEach
  hMap_2 : ThetaFunctions.MvPolynomialAlgebraicNumbers → ThetaFunctions.NumberFieldLamCondition
  hD1 : coefficientNormImpl → oneBound_21
  coefficientNormInProof_12 : coefficientNormImpl → SubringBaseCondition → oneBound_21 → StdIntermediateFieldCondition
  hD2Impl : HasDerivAtCondition_2
  hG1Impl : SubringBaseCondition → FromBlocksUCondition → CoreConditionRingEquivCondition → StdIntermediateFieldCondition → ThetaFunctions.MatrixIntermediateFieldCondition → submonoidInProof
  hG2Impl : coefficientNormImpl → CoreConditionToRCondition → ThetaFunctions.subfieldInProof_4 → idealMvPowerSeries_3
  hG3 : LieValuationPrimesCondition → LieValuationPrimesCondition_2 → StdIntermediateFieldCondition → MvPolynomialIdealCondition
  subgroupInProof_13 : TendstoFilterCondition → SymplecticGroupSubDepCondition → subgroupInProof_6
  mvPolynomialInProof_45 : mvPolynomialInProof_18 → ThetaFunctions.NumberFieldLamCondition → AddValuationCondition
  hMap_14 : LieSubmoduleCondition → LieDerivationCondition → ThetaFunctions.SubmoduleMatrixCondition_2 → MvPolynomialTotalDegreeCondition_6
  coefficientNormInProof_5 : coefficientNormImpl → SubmoduleFinrankCondition → ModelSequenceOfBlowupsCondition → LieSubmoduleCondition → LieSubmoduleSubmoduleCondition → LieValuationPrimesCondition → LieSubmoduleSubmoduleCondition_3 → MinpolyIdentitySubDepCondition
  hMap_15 : ModelSequenceOfBlowupsCondition → LieSubmoduleSubmoduleCondition_3 → StdIntermediateFieldCondition → ThetaFunctions.DerivationMvPowerSeriesCondition → MvPolynomialTotalDegreeCondition_6 → MinpolyIdentitySubDepCondition → DivisorsCardCondition_3
  coefficientNormInProof : coefficientNormImpl → SubmoduleFinrankCondition → LieSubmoduleCondition → GrpOverDetCondition → IsSymmMatrixCondition → LieSubmoduleSubmoduleCondition_5 → LieSubmoduleSubmoduleCondition → LieCastCondition
  hK1 : submoduleMatrix_9
  hT2Impl : TendstoFilterCondition → SubmoduleFinrankCondition → LieSubmoduleCondition → LieValuationPrimesCondition → SymplecticGroupSubDepCondition → CoreConditionToRCondition → LieValuationPrimesCondition_2 → ThetaFunctions.submoduleMatrix_5 → submoduleMatrix_9 → T2Impl
  coefficientNormMvPolynomial_3 : coefficientNormImpl → TendstoFilterCondition → SubmoduleFinrankCondition → LieSubmoduleCondition → matrixInProof_59 → NumberFieldIndepConditionCondition → mvPolynomialInProof_18 → NumberFieldFinrankCondition_7 → LieToRCondition → IntermediateFieldCountableCondition_2
  coefficientNormInProof_18 : coefficientNormImpl → SubmoduleFinrankCondition → ModelSequenceOfBlowupsCondition → LieSubmoduleSubmoduleCondition → LieSubmoduleSubmoduleCondition_3 → IntermediateFieldAlgebraicCondition_3
  coefficientNormMvPolynomial : coefficientNormImpl → TendstoFilterCondition → SubmoduleFinrankCondition → ModelSequenceOfBlowupsCondition → LieSubmoduleCondition → LieSubmoduleSubmoduleCondition → LieValuationPrimesCondition → SymplecticGroupSubDepCondition → mvPolynomialInProof_18 → NumberFieldFinrankCondition_7 → LieDerivationCondition → StdIntermediateFieldCondition → ThetaFunctions.DerivationMvPowerSeriesCondition → MvPolynomialTotalDegreeCondition_6 → IntermediateFieldCountableCondition_2 → IntermediateFieldAlgebraicCondition_3 → SpanBoundArithmeticActionCondition
  hcoordEach_2 : TendstoFilterCondition → StdIntermediateFieldCondition → ThetaFunctions.hcoordEach → ArithmeticActionSpanBoundCondition
  coefficientNormInProof_3 : coefficientNormImpl → ModelSequenceOfBlowupsCondition → LieValuationPrimesCondition → PrimesIntegralIdentityCondition
  subgroupInProof_18 : SubmoduleIsHomogeneousCondition → TendstoFilterCondition → ModelSequenceOfBlowupsCondition → LieSubmoduleSubmoduleCondition → LieSubmoduleSubmoduleCondition_3 → SymplecticGroupSubDepCondition → ThetaFunctions.DerivationMvPowerSeriesCondition → subgroupInProof_6 → MvPolynomialTotalDegreeCondition_6 → PrimesSubCondition
  frameInProof_17 : AddValuationWithTopCondition
  frameInProof_70 : FullConditionSubmonoidCondition
  frameInProof_71 : CanonicalHeightsModelCondition
  hCX : NumberFieldDifferentiableOnCondition_2

structure Frame : Prop where
  hL1Impl : coefficientNormImpl
  hL2 : TendstoFilterCondition
  hL3 : SubmoduleFinrankCondition
  frameInProof_5 : ModelSequenceOfBlowupsCondition
  frameInProof_10 : LieSubmoduleCondition
  frameInProof_14 : GrpOverDetCondition
  frameInProof_24 : IsSymmMatrixCondition
  frameInProof_29 : LieSubmoduleSubmoduleCondition_5
  frameInProof_13 : LieSubmoduleSubmoduleCondition
  frameInProof_19 : LieValuationPrimesCondition
  frameInProof_16 : LieSubmoduleSubmoduleCondition_3
  frameInProof_20 : SymplecticGroupSubDepCondition
  hS1 : matrixInProof_59
  frameInProof_2 : NumberFieldIndepConditionCondition
  mvPolynomialInProof_11 : mvPolynomialInProof_18
  frameInProof_12 : NumberFieldFinrankCondition_7
  frameInProof_11 : LieToRCondition
  frameInProof_52 : LieDerivationCondition
  frameInProof_26 : SubringBaseCondition
  frameInProof_46 : SubmoduleIsHomogeneousCondition
  frameInProof_58 : FromBlocksUCondition
  frameInProof_31 : CoreConditionToRCondition
  frameInProof_37 : CoreConditionRingEquivCondition
  frameInProof_35 : LieValuationPrimesCondition_2

theorem algebraicIndependentAlgebraic (h : SubmoduleMatrixFrameData) (f : Frame) : ContainsSpecialLinearCondition ∧ ContainsSpecialLinearPderivCondition ∧ (AffineHeightInlIdentityCondition → ToRCondition) := by
  obtain ⟨hFrame_99, hFrame_96, hFrame_104, hFrame_106, hFrame_108, hFrame_100, hFrame_119, hFrame_90, hFrame_112, hFrame_103, hFrame_97, hFrame_101, hFrame_115, hFrame_117, hFrame_105, hFrame_91, hFrame_116, hFrame_122, hFrame_109, polynomialIdentityCardDistinct_2, hFrame_89, hFrame_88, hFrame_120, hFrame_123⟩ := f
  have hFrame_29 := h.hA1
  have hFrame_21 := h.hA2
  have hFrame_53 := h.hA3 hFrame_21
  have hFrameIdentity_32 := h.frameInProof_4
  have hFrame_64 := h.hMap_10 hFrameIdentity_32
  have hFrame_51 := h.hB1
  have hFrame_6 := h.hB2
  have hFrameIdentity_28 := h.frameInProof_3
  have hFrameIdentity_25 := h.frameInProof_8
  have hFrame_48 := h.hMap_12 hFrame_51 hFrame_6 hFrameIdentity_28 hFrameIdentity_25
  have hFrame_25 := h.hC0Impl
  have hHcomapIdentity_3 := h.hcomapImpl
  have hSubmoduleMatrixIdentity_95 := h.submoduleMatrix_60 hFrame_29
  have hFrame_54 := h.hMap_19 hFrame_25 hSubmoduleMatrixIdentity_95
  have hFrameIdentity_37 := h.frameInProof_28
  have hSubmoduleMatrixIdentity_49 := h.submoduleMatrix_8 hFrame_29 hFrame_53 hFrame_48 hHcomapIdentity_3 hSubmoduleMatrixIdentity_95 hFrame_54 hFrameIdentity_37
  have hFrame_8 := h.hC3
  have hSubmoduleMatrixIdentity_121 := h.submoduleMatrix_21 hFrame_29 hFrame_64
  have hSubmoduleMatrixIdentity_78 := h.submoduleMatrix_28 hFrame_29
  have hSubmoduleMatrixIdentity_100 := h.submoduleMatrix_142 hFrame_29 hSubmoduleMatrixIdentity_49 hFrame_8 hSubmoduleMatrixIdentity_121 hSubmoduleMatrixIdentity_78
  have hFrame_27 := h.hD0 hFrame_29
  have hFrameIdentity_22 := h.frameInProof_9
  have hFrameIdentity_29 := h.frameInProof_25
  have hFrame_2 := h.hR1
  have hFrame_39 := h.hZ1
  have hFrame_38 := h.hZ2 hFrame_2 hFrame_39
  have hFrame_31 := h.hK0 hFrame_2
  have hFrameIdentity_35 := h.frameInProof_75
  have hFrame_46 := h.hE1
  have hFrame_13 := h.hE2Impl hFrameIdentity_29 hFrame_2
  have hFrame_50 := h.hMap_3 hSubmoduleMatrixIdentity_100 hFrameIdentity_29
  have hFrame_5 := h.hMap_7 hFrameIdentity_29 hFrame_2 hFrame_46
  have hFullConditionIdentity_5 := h.fullCondition hFrame_25 hFrame_39 hFrame_38 hFrameIdentity_35 hFrame_13 hFrame_50 hFrame_5
  have hFrame_16 := h.hF0
  have hFrame_26 := h.hF1Impl hHcomapIdentity_3
  have hFrame_19 := h.hMap_2 hHcomapIdentity_3
  have hFrame_41 := h.hD1 hFrame_99
  have hCoefficientNormIdentity_9 := h.coefficientNormInProof_12 hFrame_99 hFrame_109 hFrame_41
  have hFrame_11 := h.hD2Impl
  have hFrame_60 := h.hG1Impl hFrame_109 hFrame_89 hFrame_120 hCoefficientNormIdentity_9 hSubmoduleMatrixIdentity_95
  have hFrame_40 := h.hG2Impl hFrame_99 hFrame_88 hFrame_16
  have hFrame_44 := h.hG3 hFrame_103 hFrame_123 hCoefficientNormIdentity_9
  have hSubgroupIdentity_12 := h.subgroupInProof_13 hFrame_96 hFrame_101
  have hMvPolynomialIdentity_102 := h.mvPolynomialInProof_45 hFrame_105 hFrame_19
  have hFrame_72 := h.hMap_14 hFrame_108 hFrame_122 hFrame_39
  have hCoefficientNormIdentity_5 := h.coefficientNormInProof_5 hFrame_99 hFrame_104 hFrame_106 hFrame_108 hFrame_112 hFrame_103 hFrame_97
  have hFrame_71 := h.hMap_15 hFrame_106 hFrame_97 hCoefficientNormIdentity_9 hFrame_38 hFrame_72 hCoefficientNormIdentity_5
  have hCoefficientNormIdentity_6 := h.coefficientNormInProof hFrame_99 hFrame_104 hFrame_108 hFrame_100 hFrame_119 hFrame_90 hFrame_112
  have hFrame_4 := h.hK1
  have hFrame_55 := h.hT2Impl hFrame_96 hFrame_104 hFrame_108 hFrame_103 hFrame_101 hFrame_88 hFrame_123 hFrame_31 hFrame_4
  have hFrame_35 := h.coefficientNormMvPolynomial_3 hFrame_99 hFrame_96 hFrame_104 hFrame_108 hFrame_115 hFrame_117 hFrame_105 hFrame_91 hFrame_116
  have hCoefficientNormIdentity_10 := h.coefficientNormInProof_18 hFrame_99 hFrame_104 hFrame_106 hFrame_112 hFrame_97
  have hFrame_3 := h.coefficientNormMvPolynomial hFrame_99 hFrame_96 hFrame_104 hFrame_106 hFrame_108 hFrame_112 hFrame_103 hFrame_101 hFrame_105 hFrame_91 hFrame_122 hCoefficientNormIdentity_9 hFrame_38 hFrame_72 hFrame_35 hCoefficientNormIdentity_10
  have hHcoordEachIdentity_4 := h.hcoordEach_2 hFrame_96 hCoefficientNormIdentity_9 hFrame_26
  have hCoefficientNormIdentity_7 := h.coefficientNormInProof_3 hFrame_99 hFrame_106 hFrame_103
  have hSubgroupIdentity_23 := h.subgroupInProof_18 polynomialIdentityCardDistinct_2 hFrame_96 hFrame_106 hFrame_112 hFrame_97 hFrame_101 hFrame_38 hSubgroupIdentity_12 hFrame_72
  have hFrameIdentity_34 := h.frameInProof_17
  have e := h.frameInProof_70 hFrame_109 polynomialIdentityCardDistinct_2 hFrame_96 hFrame_108 hFrame_103 hCoefficientNormIdentity_9 hFrame_11 hFrame_27 hFrameIdentity_22 hFullConditionIdentity_5 hFrame_60 hFrame_40 hFrame_44 hSubgroupIdentity_12 hMvPolynomialIdentity_102 hCoefficientNormIdentity_5 hFrame_71
  have t := h.frameInProof_71 hFrame_109 polynomialIdentityCardDistinct_2 hFrame_96 hFrame_101 hFrame_122 hFrame_60 hSubgroupIdentity_12 hCoefficientNormIdentity_6 hFrame_55 hFrame_3 hHcoordEachIdentity_4 hCoefficientNormIdentity_7 hSubgroupIdentity_23
  exact ⟨e, t, h.hCX hCoefficientNormIdentity_5 hFrameIdentity_34 e t⟩

end SiegelModularVarieties.MumfordTateBounds
