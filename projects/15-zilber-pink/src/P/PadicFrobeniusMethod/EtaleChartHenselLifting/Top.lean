import P.PadicFrobeniusMethod.PadicCompleteAlgebras.ToECompAssoc
import P.PadicFrobeniusMethod.FormalEtaleness.PadCompEval
import P.PadicFrobeniusMethod.FormalEtaleness.PadFiniteTypeAlgebraMap
import P.PadicFrobeniusMethod.FormalEtaleness.CompAssocComapKer
import P.PadicFrobeniusMethod.FormalEtaleness.SurjectiveIffIsIntegralElem
import P.PadicFrobeniusMethod.FormalEtaleness.OnePosRingHom
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.MulLeftEqZeroIffPad
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.ValuationBound
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.ProveClosedDistanceConstraints2
import P.PadicFrobeniusMethod.WeightSupportedMatrices.JacobsonFactorial
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.ValuationSubring2
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.PadMemSpanSingletonSelf
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.DotProductNegDvdZero
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.MvPowerSeriesCoeffMul
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.Ideal
import P.PadicFrobeniusMethod.FormalEtaleness.PullBindCondition
import P.PadicFrobeniusMethod.FormalEtaleness.WeierstrassPIdentity
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.IsLocalRingPrimeRegEqLocusData
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.ProveClosedDistanceConstraints
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.CenterInvariant
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.DiagonalMapToLoc
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.LangCommuteDiagonal
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.CenterInvariant2
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.RelativeInequalityAt
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.ToEToP
import P.PadicFrobeniusMethod.LocalFrobeniusData.ToEToP
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.CoprimeOneLeftToLoc
import P.PadicFrobeniusMethod.LocalFrobeniusData.EvalSubmoduleCondition
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.TotalDegreeEqAeval
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.DifferentiableAtEqToP
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.SubmoduleNontrivialCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.ToEFa
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.Subring
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.IsUnitGtElim
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.CgPad
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.MinpolyIdentitySubalgebra
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.MulVecMulVecL

set_option autoImplicit false
namespace PureShimura.PadicEtaleCharts
open PadicFrobenius

theorem top (w : SubringCountableCondition) (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) (fb : MvPolynomialSubringCondition_2) (sumLeIsNonarchimedean : DerivationConditionMvPowerSeries) (matrixMulVec : DerivationConditionMCondition) (sr : PrimeLiftCondition) (mulIdentity_5 : PairCondition_5) (coeffIffRange : MatrixConditionMonotoneCondition_2) (bddSigmaLe : MatrixConditionSubringCondition_2)
    (matrixInProof_23 : MatrixLiftCondition_2) (gp : AddSubgroupMatrixCondition) (psImpl : InjectiveCondition) (minpolyIdentity : AlgebraicNumbersIsAlgebraicCondition) (co : SubLieCondition) (topEquivFin : IntegralBoundCenCondition) (minAnalyticAt : SpecialPointFrobenius.IsUnitMatrixCondition) (rel : ChevalleyGroups.MvPolynomialCardCondition) (aut : ChevalleyGroups.SubfieldCountableCondition) (logLeNatAbs : ChevalleyGroups.ForAllDataIsLocalRingCondition_2)
    (lb : ChevalleyGroups.IsAlgClosedLamCondition) (re : ChevalleyGroups.IsOfFinAddOrderLinearIndependent) (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (etaleLam : ElimInrBindCondition) (logBound_4 : logBound_19) : RangeAlgebraMapCondition ∧ MatrixOverCondition_2 :=
  have e2 := padEtaleLam analyticAtIdentity padEtaleLam_2
  have e3Impl := padEtaleLam_3 analyticAtIdentity
  have o := zMod_11 analyticAtIdentity padEtaleLam_2
  have un := MvPolynomialTotalDegreeCondition_10.existsMvPolynomialTotalDegree analyticAtIdentity ex
  have cl := MvPowerSeriesSliceCondition.proveClosedDistanceConstraints analyticAtIdentity
  have cn := IsOpenConvexCondition.subringEqRingHom analyticAtIdentity e3Impl
  have nb := N.subgroupEquivEval w analyticAtIdentity toAffinePoint inlEqOne padEtaleLam_2 e2 e3Impl (GMemOfEqOfMemTheory.evalEqZero_2 aut) cn (GMemOfEqOfMemTheory.valuationSubringInProof_39 aut logLeNatAbs ex analyticAtIdentity toAffinePoint cn padEtaleLam_2 e3Impl fb)
  have sp := N.isUnitGtElim w toAffinePoint padEtaleLam_2 e3Impl
  have existsSubalgebraIsAlgebraic := N.mulIdentityCard w toAffinePoint padEtaleLam_2 e2 e3Impl minpolyIdentity
  have ta := GMemOfEqOfMemTheory.minpolyIdentitySubalgebra w SplitTorusWeights.mulNonsingInvIsUnitIffIsUnitDet (GMemOfEqOfMemTheory.idealEqLog w SplitTorusWeights.mulNonsingInvIsUnitIffIsUnitDet (GMemOfEqOfMemTheory.comapIdentityCastHom a2) (GMemOfEqOfMemTheory.degreeEqPow a2 (GMemOfEqOfMemTheory.impIsPrime w)))
  have k := PureShimura.PadicFrobenius.X.subfieldInProof_5 ty nat idealIdentity fb w
  have topIdentity_2 := CommuteDiagonalDiagonalMapTheory.autDepGt k aut lb re minAnalyticAt
  have r := CommuteDiagonalDiagonalMapTheory.rtImpl k aut logLeNatAbs etaleLam ta topIdentity_2
  have c := EpsPadTheory.rowIdentity_4 w padEtaleLam_2 o analyticAtIdentity inlEqOne matrixInProof_23 cn nb sp ta
  have integrableGt := EpsPadTheory.toEToP_2 w padEtaleLam_2 o analyticAtIdentity inlEqOne matrixInProof_23 cn nb sp (GMemOfEqOfMemTheory.evalEqZero_2 aut) (ChevalleyGroups.leRflElimBound w) c (CommuteDiagonalDiagonalMapTheory.autDepGt_2 k aut matrixMvPolynomial co topEquivFin analyticAtIdentity inlEqOne padEtaleLam_2 e3Impl cn nb logBound_4 topIdentity_2 c) matrixMvPolynomial co topEquivFin
  have h := relIndexIdentity ty matrixInProof_23
  have t := zModMatrix_9 nb sp
  have isHomogeneousIdentity := matrixEtaleLam w o e3Impl toAffinePoint matrixInProof_23 psImpl (isHomogeneousEqEval_5 w o h matrixInProof_23 fb cn IsOpenConvexCondition.isRegularInProof_2 r) r MatrixDetCondition.hclImpl t adjoinEqIntermediateField
  have ge := adjoinFiniteDimensional.genMembership_3 w rel sr toAffinePoint padEtaleLam_2 e2 e3Impl o (MvPowerSeriesSliceCondition.valuationBound_15 analyticAtIdentity ex padEtaleLam_2 e2) ty nat idealIdentity fb sumLeIsNonarchimedean matrixMulVec matrixInProof_23 gp IsOpenConvexCondition.isRegularInProof_2 IsOpenConvexCondition.subfieldImpXIdentity (MatrixDetCondition.ballEval w) r integrableGt
  have on := subringInProof_3.ackMembership w padEtaleLam_2 matrixInProof_23 gp cn (ChevalleyGroups.impCoprimeFactorialOfLt w) (langSilvermanConjectureCanonical fun _ _ _ _ e _ _ => e.matrixInProof_50.up) nb r integrableGt isHomogeneousIdentity ge (existsSubalgebraIsAlgebraic isHomogeneousIdentity) (MatrixDetCondition.matrixMembership w ty nat idealIdentity minpolyIdentity r isHomogeneousIdentity (existsSubalgebraIsAlgebraic isHomogeneousIdentity))
  have ch := differentiableAtEqToP w analyticAtIdentity psImpl MatrixDetCondition.hclImpl isHomogeneousIdentity t
  have g := ToIsHausdorffIsRegularTheory.idealMemAdjoin w sr EqLiftRingHomFactorPowTheory.valuationEqMinpoly analyticAtIdentity ex toAffinePoint padEtaleLam_2 e3Impl o (MvPowerSeriesSliceCondition.valuationBound_5 toAffinePoint padEtaleLam_2 e2 e3Impl) coeffIffRange (MvPolynomialTotalDegreeCondition_10.onePosRingHom_2 analyticAtIdentity sr w) matrixInProof_23 psImpl h cn (IsOpenConvexCondition.expMemC_2 w sr sumLeIsNonarchimedean bddSigmaLe) MatrixDetCondition.hclImpl isHomogeneousIdentity ge
    (mapDomainEqDegree w o isHomogeneousIdentity on) (totalDegreeEqAeval_2 inlEqOne) ch
  have st := adjoinFiniteDimensional.sumIdentityValuationBound w rel inlEqOne cl toAffinePoint padEtaleLam_2 e3Impl un fb matrixInProof_23 psImpl cn (ChevalleyGroups.impCoprimeFactorialOfLt w) (weierstrassPIdentity w) nb r isHomogeneousIdentity on (totalDegreeEqAeval_2 inlEqOne) g
  have pr := valuationSubringToLoc_2 w analyticAtIdentity inlEqOne cl toAffinePoint padEtaleLam_2 r nb
  have tj := toj w padEtaleLam_2 e3Impl un nb h
  have lamGt := aevalIdentity w o e3Impl toAffinePoint (unitsEqMul rel) psImpl pr tj st (mapDomainEqDegree w o isHomogeneousIdentity on)
  ⟨maxLeRange w psImpl MatrixDetCondition.hclImpl (intermediateFieldEqTrdeg w e3Impl un MvPolynomialTotalDegreeCondition_10.surjectiveIffIsIntegralElem fb IsOpenConvexCondition.isRegularInProof_2 IsOpenConvexCondition.subfieldImpXIdentity (weierstrassPIdentity w) mulIdentity_5 matrixInProof_23 (unitsEqMul rel) psImpl tj g ch isHomogeneousIdentity lamGt (totalDegreeEqAeval_2 inlEqOne)) lamGt
    (toEToP w analyticAtIdentity e3Impl sr matrixMulVec IsOpenConvexCondition.distIdentity_6 matrixInProof_23 (unitsEqMul rel) psImpl pr tj st isHomogeneousIdentity), etaleLamMatrix w analyticAtIdentity inlEqOne cl toAffinePoint r t adjoinEqIntermediateField⟩

end PureShimura.PadicEtaleCharts
