import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.MixedShimuraVarieties.MixedCaseAssembly.IdealMvPowerSeries
import P.SiegelModularVarieties.PureShimuraAssembly.LieSlice
import P.SiegelModularVarieties.PureShimuraAssembly.LieBoth
import P.SiegelModularVarieties.NoetherianClosedSets.AllData
import P.MixedShimuraVarieties.MixedCaseAssembly.DerivInd
import P.MixedShimuraVarieties.MixedCaseAssembly.BIsHomogeneousX
import P.MixedShimuraVarieties.MixedCaseAssembly.MvPolynomial
import P.MixedShimuraVarieties.MixedCaseAssembly.C0Deriv
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ProductSubmodules2
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.InstNoIndexOfNat
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.MatrixMulTraceMulCycle

set_option autoImplicit false
namespace OptimalSubvarieties.UniformizingMaps
open SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
theorem symCondition_2 (r : TruncCarrier) (e : Ext) : OfAddZModCondition ∧ SymCondition ∧ SubfieldAddSubmonoidCondition :=
  have extInProof_76 : IsOpenDifferentiableOnCondition_2 := r.extInProof_76
  have extInProof_40 : MvPolynomialElimCardCondition := r.extInProof_40
  have extInProof_17 : OfAddZModCondition := r.extInProof_17 e.idealCondition e.extInProof_63
  have extInProof_38 : IsOpenConvexCondition_2 := r.extInProof_38
  have extInProof_24 : ValuationConditionSymCondition := r.extInProof_24 e.hL2 e.extInProof_10 e.extInProof_8 e.extInProof_9 e.extInProof_3 e.extInProof_86 e.extInProof_2 e.extInProof_5 extInProof_38 extInProof_40 extInProof_17
  have extInProof_39 : PolynomialDifferentiableCondition := r.extInProof_39
  have extInProof_42 : MvPolynomialSubgroupCondition_12 := r.extInProof_42 e.extInProof_86 e.extInProof_73
  have extInProof_36 : MvPolynomialAnalyticOnNhdCondition := r.extInProof_36 e.extInProof_90
  have extInProof_45 : MvPolynomialSubgroupCondition_29 := r.extInProof_45 e.extInProof_86 e.extInProof_90 extInProof_42 extInProof_36
  have extInProof_50 : MatrixIsPreconnectedCondition_2 := r.extInProof_50 e.elimCondition_5 e.extInProof_32 e.extInProof_31 e.extInProof_82 e.hF1Impl e.hMap_2 e.hmapSpan extInProof_39 extInProof_45
  have extInProof_47 : SubmoduleAnalyticOnNhdCondition_2 := r.extInProof_47
  have symCondition : MatrixIsPreconnectedCondition := r.symCondition e.extInProof_30 e.extInProof_31 e.hMap_2
  have conjInProof_22 : ValuationConditionDifferentiableOn := pairIdentityValuationBound_2 e.extInProof_2 e.inlInr extInProof_76 extInProof_40 extInProof_17 extInProof_24 extInProof_50 extInProof_47 symCondition
  have extInProof_77 : SubmoduleSymCondition_2 := r.extInProof_77 e.extInProof e.hU2Impl
  have extInProof_74 : LieMvPolynomialCondition_2 := r.extInProof_74 e.idealCondition e.frameInProof_28 e.extInProof_9 extInProof_77
  have extInProof_37 : SubmoduleSpanBoundCondition := r.extInProof_37 e.submoduleMatrix_88 e.hJ2 e.extInProof_86
  have extInProof_41 : AnalyticOnNhdMapsToCondition_2 := r.extInProof_41 e.hJ1 e.hJ2 e.idealCondition e.extInProof_62
  have extInProof_43 : FiniteDimensionalNumberField := r.extInProof_43 e.extInProof_8 extInProof_41
  have extInProof_33 : ValuationConditionContainsSpecial := r.extInProof_33 e.extInProof_63 extInProof_38 extInProof_17 extInProof_37 extInProof_43 extInProof_50
  have extInProof_49 : SubmoduleInrSubmoduleCondition := r.extInProof_49 e.extInProof_26 e.extInProof_44 e.extInProof_34 e.extInProof_48
  have extInProof_27 : ValuationConditionSubgroupCondition := r.extInProof_27 e.hL2 e.extInProof_10 e.extInProof_8 e.extInProof_86 e.extInProof_91 e.extInProof_63 e.extInProof_2 extInProof_17 extInProof_49
  have hInlInrIdentity : MatrixSubmoduleCondition_10 := submoduleMatrix_72 e.extInProof_86 e.extInProof_91 e.inlInr
  have extInProof_52 : SubmonoidMatrixSubmoduleCondition := r.extInProof_52 e.inlInr extInProof_47
  have hInfinitePlaceIdentity_7 : SymCondition := goodValuationBound e.extInProof_13 e.extInProof_63 e.extInProof_2 e.extInProof_35 extInProof_17 extInProof_24 extInProof_33 extInProof_49 extInProof_27 hInlInrIdentity extInProof_52 symCondition
  have extInProof_59 : MvPolynomialCondition_11 := r.extInProof_59
  have hHV : ArithmeticUnivCondition := r.hHV e.extInProof e.hJ1 e.idealCondition e.extInProof_18
  have hHT : AffineHeightInlIdentityCondition := r.hHT e.idealCondition
  have extInProof_85 : MvPolynomialSubgroupCondition_37 := r.extInProof_85 hHV hHT e.extInProof_14
  have extInProof_89 : SubmoduleCondition_13 := r.extInProof_89 e.extInProof_94 hHV hHT e.extInProof_98 extInProof_85
  have extInProof_87 : MvPolynomialSubgroupCondition_33 := r.extInProof_87 e.hJ1 e.idealCondition e.extInProof_46 e.hA3 e.extInProof_100
  have extInProof_88 : MatrixMorGtCondition := r.extInProof_88
  have extInProof_56 : MvPolynomialCondition_12 := r.extInProof_56 e.hL2 e.extInProof_10 e.extInProof_8 e.extInProof_86 extInProof_41 extInProof_77 extInProof_88
  have extInProof_58 : PrimrecSubringCondition := r.extInProof_58 hHV hHT
  have extInProof_22 : MvPolynomialSubgroupCondition_6 := r.extInProof_22 e.frameInProof_28
  have extInProof_4 : SSImpl := r.extInProof_4 e.extInProof e.hU2Impl e.idealCondition e.extInProof_95 e.extInProof_14 extInProof_22
  have extInProof_81 : MvPolynomialSubgroupCondition_30 := r.extInProof_81 hHT extInProof_58 extInProof_4
  have extInProof_16 : SubmoduleMatrixCondition_4 := r.extInProof_16
  have extInProof_75 : SubringSubmoduleCondition_5 := r.extInProof_75
  have extInProof_64 : SubringStabCondition := r.extInProof_64 e.hJ1 extInProof_41
  have extInProof_53 : MvPolynomialSubgroupCondition_9 := r.extInProof_53 e.hMap_19 e.frameInProof_28 e.hK2 extInProof_42
  have extInProof_25 : MatrixPosDefCondition_4 := r.extInProof_25 e.extInProof
  have extInProof_54 : StabSubringCondition_3 := r.extInProof_54 hHV hHT extInProof_4
  have extInProof_80 : StabSubringCondition_4 := r.extInProof_80 e.extInProof e.hJ1 e.idealCondition e.extInProof_18 extInProof_53 extInProof_25 extInProof_22 extInProof_54
  have torsionPoints_3 : TorsionPointsImpl := r.torsionPoints_3
  have hD0 : D0Impl := r.hD0 torsionPoints_3 extInProof_81 extInProof_75 extInProof_64 extInProof_80
  have extInProof_60 : SubmoduleSpanCondition_21 := r.extInProof_60 extInProof_22 extInProof_89
  have hW1Impl : uniformPointsIffValuationSubring := r.hW1Impl extInProof_81 extInProof_16 extInProof_75 extInProof_64 extInProof_80 hD0 extInProof_60
  have extInProof_71 : DifferentiableOnExpCondition := r.extInProof_71 e.extInProof_62
  have extInProof_55 : StabSubringCondition_2 := r.extInProof_55 e.hJ1 extInProof_89 extInProof_54
  have extInProof_51 : IsOpenDifferentiableOnCondition_3 := r.extInProof_51 e.extInProof e.hJ1 e.idealCondition extInProof_41 extInProof_53 extInProof_71 extInProof_22 extInProof_89 extInProof_55
  have hW2Impl : IsOpenConvexCondition := r.hW2Impl extInProof_81 extInProof_89 extInProof_16 extInProof_64 extInProof_51
  have extInProof_66 : SubmoduleCondition_39 := r.extInProof_66 torsionPoints_3
  have intCard_3 : BinaryPolynomialIsAlgClosedCondition := r.intCard_3 torsionPoints_3 extInProof_66
  have extInProof_57 : SubmoduleAdjoinCondition := r.extInProof_57 e.extInProof_7 e.extInProof_10 torsionPoints_3 intCard_3
  have hFrameIdentity_9 : MvPolynomialSymCondition := monSpanBound e.hL2 e.frameInProof_20 e.extInProof_7 e.extInProof_10 e.extInProof_8 e.extInProof_9 e.extInProof_20 e.extInProof_23 e.extInProof_86 e.submoduleCondition_26 e.extInProof_100 extInProof_89 extInProof_87 extInProof_56 hW1Impl hW2Impl extInProof_57
  have extInProof_65 : CharZeroIsAlgClosedCondition := r.extInProof_65 e.hL2 e.frameInProof_13 e.frameInProof_20 e.extInProof_92 e.extInProof_10 e.extInProof_8
  have extInProof_84 : MvPolynomialSubgroupCondition_40 := r.extInProof_84 e.extInProof e.inlInr e.frameInProof_28 extInProof_45
  have extInProof_61 : SubgroupLieCondition := r.extInProof_61 e.hL3 e.frameInProof_10 e.extInProof_10
  have extInProof_69 : LieSubmoduleCondition_2 := r.extInProof_69 e.extInProof e.hU2Impl e.extInProof_7
  have extInProof_70 : MvPolynomialSubgroupCondition := r.extInProof_70 e.hL1Impl e.frameInProof_10
  have extInProof_78 : LieToCCondition := r.extInProof_78 e.hL3 e.frameInProof_10
  have extInProof_72 : LieSubmoduleCondition_4 := r.extInProof_72 e.extInProof_7 e.extInProof_9 e.extInProof_23 extInProof_70 extInProof_78
  have extInProof_67 : HImageDisjointAckConditionCondition := r.extInProof_67 e.extInProof_7 e.extInProof_10 e.extInProof_9 e.extInProof_20 extInProof_72
  have hRootFixIdentity : SubfieldAddSubmonoidCondition := rootFix e.extInProof e.extInProof_82 e.extInProof_96 e.hB2 e.extInProof_99 extInProof_59 extInProof_39 hFrameIdentity_9 extInProof_65 extInProof_84 extInProof_61 extInProof_69 extInProof_67
  ⟨extInProof_17, hInfinitePlaceIdentity_7, hRootFixIdentity⟩
end OptimalSubvarieties.UniformizingMaps
namespace MixedShimura.MidExtTheory
open PureShimura
theorem maxFactorial : OptimalSubvarieties.UniformizingMaps.OfAddZModCondition ∧ OptimalSubvarieties.UniformizingMaps.SymCondition ∧ OptimalSubvarieties.UniformizingMaps.SubfieldAddSubmonoidCondition := OptimalSubvarieties.UniformizingMaps.symCondition_2 (MixedSiegelCaseAssembly.submoduleMatrixSubgroup_7 ⟨⟩) (MixedSiegelCaseAssembly.extInProof_68 ⟨⟩)
theorem pts : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition := SymplecticEmbeddingZilberPink.VecDotProductVecVecEqZeroIffTheory.cardEqMinpoly (MixedSiegelCaseAssembly.coefficientNormInProof_6 ⟨⟩) (MixedSiegelCaseAssembly.hselfUnfoldAllData ⟨⟩) (MixedSiegelCaseAssembly.hselfUnfold_3 ⟨⟩) (MixedSiegelCaseAssembly.mvPolynomialInProof_62 ⟨⟩) (MixedSiegelCaseAssembly.allDataSubmoduleMatrix_2 ⟨⟩)
theorem gEqInl : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2 := SymplecticEmbeddingZilberPink.SmulOfPreconnectedSpaceTheory.gEqInl (MixedSiegelCaseAssembly.coefficientNormInProof_6 ⟨⟩) (MixedSiegelCaseAssembly.hselfUnfoldAllData ⟨⟩)
theorem spanIdentity_13 : AdelicGaloisAction.DerivationCondition_3 := AdelicGaloisAction.arithmeticActionSubring.spanIdentity_13 (MixedSiegelCaseAssembly.coefficientNormInProof_6 ⟨⟩) (MixedSiegelCaseAssembly.hselfUnfoldAllData ⟨⟩) pts gEqInl
theorem derivationCondition_2 : AdelicGaloisAction.DerivationCondition := AdelicGaloisAction.arithmeticActionSubring.derivationCondition_2 (MixedSiegelCaseAssembly.coefficientNormInProof_6 ⟨⟩) (MixedSiegelCaseAssembly.schemeSettingCoefficientNorm ⟨⟩)
theorem uniformPoints_3 : AdelicGaloisAction.SubringSpanBoundCondition := AdelicGaloisAction.arithmeticActionSubring.uniformPoints_3
  (MixedSiegelCaseAssembly.coefficientNormInProof_6 ⟨⟩) (MixedSiegelCaseAssembly.schemeSettingCoefficientNorm ⟨⟩) (MixedSiegelCaseAssembly.coefficientNormInProof_21 ⟨⟩) (MixedSiegelCaseAssembly.coefficientNormSubmoduleMatrix_2 ⟨⟩) (MixedSiegelCaseAssembly.coefficientNormInProof_19 ⟨⟩) (PureShimuraFromComplexityBound.canonicalHeights_7 ⟨⟩)
theorem equivPerm : AdelicGaloisAction.SubgroupMemPtsCondition_2 := AdelicGaloisAction.arithmeticActionSubring.coefficientNormReplace
  (MixedSiegelCaseAssembly.submoduleMatrixCoefficientNorm_4 ⟨⟩) (MixedSiegelCaseAssembly.submoduleMatrix_39 ⟨⟩) (MixedSiegelCaseAssembly.submoduleMatrixCoefficientNorm_2 ⟨⟩) (MixedSiegelCaseAssembly.hnormalHcAllData ⟨⟩) (MixedSiegelCaseAssembly.coefficientNormInProof_14 ⟨⟩) (MixedSiegelCaseAssembly.coefficientNormInProof_21 ⟨⟩)
  (MixedSiegelCaseAssembly.coefficientNormInProof_19 ⟨⟩) (MixedSiegelCaseAssembly.allDataSubmoduleMatrix ⟨⟩) (MixedSiegelCaseAssembly.submoduleMatrixIdealCondition_3 ⟨⟩) (SymplecticEmbeddingZilberPink.ToCConjOfRealTheory.vEqZero pts gEqInl) (PureShimuraFromComplexityBound.mvPolynomialInProof_58 ⟨⟩)
  (PureShimuraFromComplexityBound.canonicalHeights_7 ⟨⟩)
theorem mvPolynomialInProof_42 : AdelicGaloisAction.SubgroupZModCondition_3 := AdelicGaloisAction.DeprecatedSepTheory.mvPolynomialInProof_42 (PureShimuraFromComplexityBound.subgroupZMod_17 ⟨⟩)
theorem mvPolynomialInProof_113 : AdelicGaloisAction.SubgroupSubmoduleCondition_2 := AdelicGaloisAction.DeprecatedSepTheory.mvPolynomialInProof_113
  (PureShimuraFromComplexityBound.submoduleMatrixIdealCondition ⟨⟩) (PureShimuraFromComplexityBound.lieInProof_11 ⟨⟩) (PureShimuraFromComplexityBound.lieInProof_10 ⟨⟩) (PureShimuraFromComplexityBound.canonicalHeights_7 ⟨⟩) (PureShimuraFromComplexityBound.lieLieTheor ⟨⟩)
  (PureShimuraFromComplexityBound.lieLieTheor_2 ⟨⟩) (PureShimuraFromComplexityBound.mvPolynomialInProof_58 ⟨⟩) (PureShimuraFromComplexityBound.mvPolynomialInProof_66 ⟨⟩) (PureShimuraFromComplexityBound.mvPolynomialInProof_48 ⟨⟩) (PureShimuraFromComplexityBound.mvPolynomialInProof_68 ⟨⟩)
  (PureShimuraFromComplexityBound.subringSubgroupZMod ⟨⟩) (PureShimuraFromComplexityBound.mvPolynomialInProof_164 ⟨⟩) (PureShimuraFromComplexityBound.mvPolynomialInProof_190 ⟨⟩)
theorem psImpl : AdelicGaloisAction.submoduleInProof_10 := AdelicGaloisAction.DeprecatedSepTheory.psImpl
  (PureShimuraFromComplexityBound.canonicalHeights_7 ⟨⟩) (PureShimuraFromComplexityBound.mvPolynomialInProof_195 ⟨⟩) (PureShimuraFromComplexityBound.subgroupZMod_22 ⟨⟩) (PureShimuraFromComplexityBound.subgroupZMod_17 ⟨⟩) (PureShimuraFromComplexityBound.subgroupZModSubmonoid ⟨⟩)
  (PureShimuraFromComplexityBound.subgroupZModModel ⟨⟩) mvPolynomialInProof_113 mvPolynomialInProof_42 equivPerm
theorem betaTriMem : OptimalSubvarieties.ThetaGaloisOrbits.SubringNumberFieldCondition_2 := MixedSiegelCaseAssembly.submoduleSubmoduleExt_4 ⟨⟩
section
open PureShimura.Z
theorem valuationBoundImage : Z.IdealIdentityAlgebraicNumbers := IsPrimeMvPolynomialCondition.secLim (PureShimuraFromComplexityBound.submoduleFieldIntermediateField ⟨⟩) OptimalSubvarieties.ThetaGaloisOrbits.K.detIdentityTendsto (PureShimuraFromComplexityBound.submoduleField_4 ⟨⟩) (PureShimuraFromComplexityBound.submoduleMatrixCoefficientNorm ⟨⟩) A.freeAlgebraLePow A.analyticAtConstOfForall A.conclusionInProof_2 A.valuationBound_5
theorem overSpec : Z.FiniteDimensionalFinrankCondition := subringInProof.overSpec (PureShimuraFromComplexityBound.subgroupZModYPairCondition ⟨⟩) (PureShimuraFromComplexityBound.subgroupZModSubmodule_2 ⟨⟩)
theorem subMembership : Z.SubringSubCondition := subringInProof.subMembership (PureShimuraFromComplexityBound.subringInProof_46 ⟨⟩) (PureShimuraFromComplexityBound.subringLie ⟨⟩) (PureShimuraFromComplexityBound.powerSeriesCoefficientNorm ⟨⟩) A.algebraicNumbersRange overSpec
theorem adjoinIffSubmodule : Z.PrimeOddCondition := subringInProof.adjoinIffSubmodule (PureShimuraFromComplexityBound.subringInProof_46 ⟨⟩) (PureShimuraFromComplexityBound.subringLie ⟨⟩) A.den A.instValuationSubringMax
theorem xGtFromCols : Z.AlgebraicNumbersCondition_4 :=
  have cn := PureShimuraFromComplexityBound.subringInProof_46 ⟨⟩
  have addBound_2 := PureShimuraFromComplexityBound.subringLie ⟨⟩
  have matrixInProof_30 := PureShimuraFromComplexityBound.subringInProof_87 ⟨⟩
  have minpolyIdentity := PureShimuraFromComplexityBound.lieSubringLie ⟨⟩
  valuationSubringInProof.impSymInjInd arithmeticInProof_3.impSym arithmeticInProof_3.injInd A.freeAlgebraLePow addBound_2 minpolyIdentity cn (PureShimuraFromComplexityBound.subringInProof_52 ⟨⟩) L.canonicalHeights (PureShimuraFromComplexityBound.subringLie_2 ⟨⟩) (submonoidCondition.finInf cn addBound_2) submonoidCondition.mulCommLinearMap
    (arithmeticInProof_3.trdegEqCardinal cn submonoidCondition.mid submonoidCondition.mulCommLinearMap) (idealMvPolynomial_2.intermediateFieldSingleMembership (ForAllDataInProof.sysFullLow cn addBound_2 matrixInProof_30) cn) (arithmeticInProof_3.jt (ForAllDataInProof.mvPolynomialEqZero cn addBound_2 matrixInProof_30 (PureShimuraFromComplexityBound.subringLieTheor ⟨⟩))
      (idealMvPolynomial_2.minpolyIdentitySingleMembership (ForAllDataInProof.low cn addBound_2 matrixInProof_30) (ForAllDataInProof.sysFullLow cn addBound_2 matrixInProof_30) submonoidCondition.mulCommLinearMap (PureShimuraFromComplexityBound.lieSubring ⟨⟩) minpolyIdentity cn)) (subringInProof.mvPolynomialEqT minpolyIdentity (PureShimuraFromComplexityBound.denSymAllData ⟨⟩))
    (DiffEqEmptyMemOfFrequentlyOfTheory.bijAnalyticAtPiIff (PureShimuraFromComplexityBound.coefficientNormHselfUnfold ⟨⟩) L.continuousContinuous L.comapIdentityConnectedComponentIn (PureShimuraFromComplexityBound.lieTheorHscalar ⟨⟩) (PureShimuraFromComplexityBound.lieTheorHscalar_2 ⟨⟩) (PureShimuraFromComplexityBound.submoduleMatrixSubringLie ⟨⟩)) subringInProof.conclusionInProof subMembership
end
theorem ofRealIdentity (S : EvenAevalIdentityValuationData) (e : ContainsSpecialLinearCondition S) : ToRCondition S := PureShimuraFromComplexityBound.subgroupZModSubIff ⟨⟩ S e (PureShimuraFromComplexityBound.spanBound_14 ⟨⟩ S e) (PureShimuraFromComplexityBound.subgroupZModFindLie ⟨⟩ S)
theorem continuousLinearMapProj : MonodromyBounds.MatrixContainsSpecialLinearCondition := PureShimuraFromComplexityBound.subgroupSubalgebra_7 ⟨⟩
theorem aevalIff_29 : OptimalSubvarieties.ThetaGaloisOrbits.NumberFieldIsAlgebraicCondition_2 := MixedSiegelCaseAssembly.fixElimAdjoinMembership ⟨⟩
theorem inlMemCone : SiegelModularVarieties.IdealMvPolynomialCondition_4 := PureShimuraFromComplexityBound.submoduleMatrixIdealCondition ⟨⟩
theorem aevalIff_3 (S : EvenAevalIdentityValuationData) (D : Dt) : H.ExpSymCharZeroCondition (S.C D) := PureShimuraFromComplexityBound.aevalIffSubgroupZMod ⟨⟩ (PureShimuraFromComplexityBound.lieLieTheor ⟨⟩) (PureShimuraFromComplexityBound.subgroupZModSubgroup ⟨⟩) (PureShimuraFromComplexityBound.subgroupZModSubmodule ⟨⟩) S D
end MixedShimura.MidExtTheory
namespace MixedShimura
open MidExtTheory
theorem submoduleFrameSubalgebra : SubmoduleFrameSubalgebraEmbGraphData := ⟨
  (MixedSiegelCaseAssembly.coefficientNormCount ⟨⟩), (MixedSiegelCaseAssembly.submoduleFrame_3 ⟨⟩), (MixedSiegelCaseAssembly.submoduleFrame_6 ⟨⟩), (MixedSiegelCaseAssembly.tUConditionSubmoduleFrame ⟨⟩), (MixedSiegelCaseAssembly.subalgebraInProof_114 ⟨⟩), (MixedSiegelCaseAssembly.monoSubfieldSubmoduleFrame ⟨⟩),
  maxFactorial.1, (MixedSiegelCaseAssembly.hscalarSubmoduleField ⟨⟩), (MixedSiegelCaseAssembly.submoduleField_4 ⟨⟩)⟩
theorem lieCanonicalHeights : LieCanonicalHeightsAddBoundGraphData := ⟨
  (PureShimuraFromComplexityBound.lieInProof_11 ⟨⟩), (PureShimuraFromComplexityBound.lieInProof_10 ⟨⟩), (PureShimuraFromComplexityBound.canonicalHeights_7 ⟨⟩), (PureShimuraFromComplexityBound.lieLieTheor ⟨⟩), (PureShimuraFromComplexityBound.lieLieTheor_2 ⟨⟩),
  (PureShimuraFromComplexityBound.lieCanonicalHeights_2 ⟨⟩), (PureShimuraFromComplexityBound.lieHcMin_2 ⟨⟩), (PureShimuraFromComplexityBound.lieHcMin ⟨⟩), (PureShimuraFromComplexityBound.lieHcMin_3 ⟨⟩), (PureShimuraFromComplexityBound.findFindLie ⟨⟩),
  (PureShimuraFromComplexityBound.canonicalHeightsMvPolynomial_2 ⟨⟩), (PureShimuraFromComplexityBound.canonicalHeightsMvPolynomial ⟨⟩), (PureShimuraFromComplexityBound.canonicalHeightsSubgroupZMod ⟨⟩), (PureShimuraFromComplexityBound.lieTheorSubring ⟨⟩), (PureShimuraFromComplexityBound.subringCount ⟨⟩),
  (PureShimuraFromComplexityBound.findLie ⟨⟩), (PureShimuraFromComplexityBound.subringSubgroupZMod ⟨⟩), (PureShimuraFromComplexityBound.mvPolynomialCanonicalHeights ⟨⟩), (PureShimuraFromComplexityBound.submoduleMatrixCanonicalHeights ⟨⟩), (PureShimuraFromComplexityBound.lieTheor ⟨⟩),
  (PureShimuraFromComplexityBound.lieLieTheor_3 ⟨⟩), (PureShimuraFromComplexityBound.lieTheorSubring_2 ⟨⟩), (PureShimuraFromComplexityBound.lieTheorHsRange ⟨⟩), (PureShimuraFromComplexityBound.hsRangeCountCount ⟨⟩), (PureShimuraFromComplexityBound.hsRangeCountCount_2 ⟨⟩),
  (PureShimuraFromComplexityBound.subringInProof_46 ⟨⟩), (PureShimuraFromComplexityBound.subringInProof_139 ⟨⟩), (PureShimuraFromComplexityBound.subringLie ⟨⟩), (PureShimuraFromComplexityBound.lieSubringLie ⟨⟩),
  (PureShimuraFromComplexityBound.uniformBounds_32 ⟨⟩), (PureShimuraFromComplexityBound.lieSubring ⟨⟩), (PureShimuraFromComplexityBound.allDataKeyHconn ⟨⟩), (PureShimuraInputs.haveIConvexEquivPerm ⟨⟩), (PureShimuraInputs.idealIdentityLieTheor ⟨⟩),
  (PureShimuraFromComplexityBound.lieTheorHscalar_2 ⟨⟩), (PureShimuraFromComplexityBound.mvPolynomialInProof_58 ⟨⟩), (PureShimuraFromComplexityBound.mvPolynomialInProof_66 ⟨⟩), (PureShimuraFromComplexityBound.mvPolynomialInProof_48 ⟨⟩),
  (PureShimuraFromComplexityBound.mvPolynomialInProof_68 ⟨⟩), (PureShimuraFromComplexityBound.mvPolynomialInProof_195 ⟨⟩), (PureShimuraFromComplexityBound.mvPolynomialInProof_190 ⟨⟩), (PureShimuraFromComplexityBound.mvPolynomialInProof_79 ⟨⟩)⟩
theorem spanIdentityUniformPoints : SubgroupZModSpanIdentityDerivation := ⟨
  (PureShimuraFromComplexityBound.subgroupZMod_22 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_17 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_27 ⟨⟩), spanIdentity_13, derivationCondition_2, uniformPoints_3, equivPerm, mvPolynomialInProof_42, mvPolynomialInProof_113, psImpl,
  (PureShimuraFromComplexityBound.subgroupZModSubmodule_2 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_30 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZModTypCondition ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_14 ⟨⟩),
  (PureShimuraFromComplexityBound.subgroupZModMatrixCondition ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_40 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_35 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_21 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_37 ⟨⟩),
  (PureShimuraFromComplexityBound.subgroupZMod_43 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZModModel ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_25 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_19 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZModSubgroup ⟨⟩),
  (PureShimuraFromComplexityBound.subgroupSubalgebraCanonicalHeights ⟨⟩)⟩
theorem o : idealMvPowerSeries := ⟨
  (PureShimuraFromComplexityBound.subgroupZMod_36 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_47 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_23 ⟨⟩), (PureShimuraFromComplexityBound.subgroupZMod_38 ⟨⟩), maxFactorial.2.1, maxFactorial.2.2,
  (PureShimuraInputs.matrixCondition_36 ⟨⟩), (MixedSiegelCaseAssembly.coefficientNormSubmoduleFrame ⟨⟩), betaTriMem, aevalIff_29, valuationBoundImage, xGtFromCols, subMembership, overSpec, adjoinIffSubmodule, PureShimura.Z.A.toRingHomAlgebraMap,
  (PureShimuraFromComplexityBound.submoduleCanonicalHeights_2 ⟨⟩), ofRealIdentity, continuousLinearMapProj, aevalIff_3, inlMemCone⟩
end MixedShimura
