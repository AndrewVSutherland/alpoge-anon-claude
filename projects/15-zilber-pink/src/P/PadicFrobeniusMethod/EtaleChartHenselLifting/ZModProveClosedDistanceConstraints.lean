import P.PadicFrobeniusMethod.EtaleChartHenselLifting.Top
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FormalEtaleness.OnePosRingHom2
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.MatrixSubringInstMax
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.TermMk
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.MulIdentityEtaleLam
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition
import P.PadicFrobeniusMethod.FormalEtaleness.MatrixSubringLeRfl
import P.PadicFrobeniusMethod.LocalFrobeniusData.SubmoduleMatrixSubring
import P.PadicFrobeniusMethod.FormalEtaleness.MatrixSubringElimBound
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.OnePosProveClosedDistance
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.IncRowIdentity
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.ValuationSubring
import P.PadicFrobeniusMethod.FormalEtaleness.MatrixSubringElimBound2
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.MatrixSubring
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.ElimBoundZMod
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.XIdentityMemSpanSingletonSelf
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition5
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.MvPolynomialTopCondition5
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.MvPolynomialTopCondition8
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.CoeffWellFoundedLT
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.MvPolynomialTop2
import P.PadicFrobeniusMethod.LocalFrobeniusData.DvdMulRightSubEqZero
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.MatrixSubringElimBound2
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition6
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.MinpolyIdentitySubalgebra2
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.MatrixSubringElimBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
namespace PureShimura.PadicEtaleCharts
open PadicFrobenius
theorem zModProveClosedDistanceConstraints (w : SubringCountableCondition) (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (fb : MvPolynomialTopCondition_2) (sumLeIsNonarchimedean : MvPolynomialTopCondition_14) (matrixMulVec : MvPolynomialTopCondition_26) (sr : PrimeLiftCondition) (mulIdentity_5 : MvPolynomialTopCondition_42) (coeffIffRange : MvPolynomialTopCondition_39) (bddSigmaLe : MvPolynomialTopCondition_41)
    (matrixInProof_23 : MvPolynomialTopCondition_12) (gp : MvPolynomialTopCondition_7) (psImpl : MvPolynomialTopCondition_15) (minpolyIdentity : AlgebraicNumbersIsAlgebraicCondition) (co : DetMatrixCondition_3) (topEquivFin : SubalgebraStdCondition) (minAnalyticAt : SpecialPointFrobenius.MvPolynomialTopCondition_56) (rel : ChevalleyGroups.MvPolynomialTopCondition_23) (aut : ChevalleyGroups.MvPolynomialTopCondition_3) (logLeNatAbs : ChevalleyGroups.MvPolynomialTopCondition_36)
    (lb : ChevalleyGroups.MvPolynomialTopCondition_67) (re : ChevalleyGroups.MvPolynomialTopCondition_24) (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (etaleLam : MvPolynomialTopCondition_107) (logBound_4 : MvPolynomialTopCondition_110) : MvPolynomialTopCondition_60 ∧ MvPolynomialTopCondition_33 :=
  have e2 := padEtaleLam analyticAtIdentity padEtaleLam_2
  have e3Impl := padEtaleLam_3 analyticAtIdentity
  have o := zMod_11 analyticAtIdentity padEtaleLam_2
  have un := MvPolynomialTotalDegreeCondition_10.existsMvPolynomialTotalDegree analyticAtIdentity ex
  have cl := MvPowerSeriesSliceCondition.proveClosedDistanceConstraints analyticAtIdentity
  have cn := IsOpenConvexCondition.xIdentity_101 analyticAtIdentity e3Impl
  have nb := N.matrixSubringElimBound_3 w analyticAtIdentity toAffinePoint inlEqOne padEtaleLam_2 e2 e3Impl (GMemOfEqOfMemTheory.twoInProof_6 aut) cn (GMemOfEqOfMemTheory.valuationSubringInProof_85 aut logLeNatAbs ex analyticAtIdentity toAffinePoint cn padEtaleLam_2 e3Impl fb)
  have sp := N.matrixSubringElimBound_5 w toAffinePoint padEtaleLam_2 e3Impl
  have existsSubalgebraIsAlgebraic := N.matrixSubringElimBound_4 w toAffinePoint padEtaleLam_2 e2 e3Impl minpolyIdentity
  have ta := GMemOfEqOfMemTheory.minpolyIdentitySubalgebra_2 w SplitTorusWeights.mulNonsingInvIsUnitIffIsUnitDet (GMemOfEqOfMemTheory.idealEqLog w SplitTorusWeights.mulNonsingInvIsUnitIffIsUnitDet (GMemOfEqOfMemTheory.comapIdentityCastHom a2) (GMemOfEqOfMemTheory.degreeEqPow a2 (GMemOfEqOfMemTheory.impIsPrime w)))
  have k := PureShimura.PadicFrobenius.X.matrixSubring ty nat idealIdentity fb w
  have topIdentity_2 := CommuteDiagonalDiagonalMapTheory.mvPolynomialTop_19 k aut lb re minAnalyticAt
  have r := CommuteDiagonalDiagonalMapTheory.mvPolynomialTop_21 k aut logLeNatAbs etaleLam ta topIdentity_2
  have c := EpsPadTheory.subalgebraSubmoduleMatrixSubring w padEtaleLam_2 o analyticAtIdentity inlEqOne matrixInProof_23 cn nb sp ta
  have integrableGt := EpsPadTheory.incRowIdentity w padEtaleLam_2 o analyticAtIdentity inlEqOne matrixInProof_23 cn nb sp (GMemOfEqOfMemTheory.twoInProof_6 aut) (ChevalleyGroups.matrixSubringLeRfl w) c (CommuteDiagonalDiagonalMapTheory.mvPolynomialTop_29 k aut matrixMvPolynomial co topEquivFin analyticAtIdentity inlEqOne padEtaleLam_2 e3Impl cn nb logBound_4 topIdentity_2 c) matrixMvPolynomial co topEquivFin
  have h := matrixInProof_503 ty matrixInProof_23
  have t := zMod_163 nb sp
  have isHomogeneousIdentity := matrixEtaleLam_2 w o e3Impl toAffinePoint matrixInProof_23 psImpl (matrixInProof_621 w o h matrixInProof_23 fb cn IsOpenConvexCondition.memSpanSingletonSelf r) r MatrixDetCondition.onePosProveClosedDistance t matrixLamGt_2
  have ge := adjoinFiniteDimensional.zModRel w rel sr toAffinePoint padEtaleLam_2 e2 e3Impl o (MvPowerSeriesSliceCondition.valuationBound_15 analyticAtIdentity ex padEtaleLam_2 e2) ty nat idealIdentity fb sumLeIsNonarchimedean matrixMulVec matrixInProof_23 gp IsOpenConvexCondition.memSpanSingletonSelf IsOpenConvexCondition.xIdentityMemSpanSingletonSelf (MatrixDetCondition.matrixSubringInstMax_3 w) r integrableGt
  have on := subringInProof_3.injectiveIdentityMatrix w padEtaleLam_2 matrixInProof_23 gp cn (ChevalleyGroups.matrixSubringElimBound_2 w) (fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ => e.matrixInProof_50.up⟩) nb r integrableGt isHomogeneousIdentity ge (existsSubalgebraIsAlgebraic isHomogeneousIdentity) (MatrixDetCondition.submoduleMatrixSubring w ty nat idealIdentity minpolyIdentity r isHomogeneousIdentity (existsSubalgebraIsAlgebraic isHomogeneousIdentity))
  have ch := mulIdentityEtaleLam w analyticAtIdentity psImpl MatrixDetCondition.onePosProveClosedDistance isHomogeneousIdentity t
  have g := ToIsHausdorffIsRegularTheory.matrixZMod_29 w sr EqLiftRingHomFactorPowTheory.valuationEqMinpoly analyticAtIdentity ex toAffinePoint padEtaleLam_2 e3Impl o (MvPowerSeriesSliceCondition.valuationBound_5 toAffinePoint padEtaleLam_2 e2 e3Impl) coeffIffRange (MvPolynomialTotalDegreeCondition_10.onePosRingHom analyticAtIdentity sr w) matrixInProof_23 psImpl h cn (IsOpenConvexCondition.matrixSubring_19 w sr sumLeIsNonarchimedean bddSigmaLe) MatrixDetCondition.onePosProveClosedDistance isHomogeneousIdentity ge
    (zModMono w o isHomogeneousIdentity on) (dvdMulRightSubEqZero inlEqOne) ch
  have st := adjoinFiniteDimensional.matrixRel w rel inlEqOne cl toAffinePoint padEtaleLam_2 e3Impl un fb matrixInProof_23 psImpl cn (ChevalleyGroups.matrixSubringElimBound_2 w) (matrixSubringElimBound w) nb r isHomogeneousIdentity on (dvdMulRightSubEqZero inlEqOne) g
  have pr := valuationSubringToLoc w analyticAtIdentity inlEqOne cl toAffinePoint padEtaleLam_2 r nb
  have tj := valuationSubringInProof_58 w padEtaleLam_2 e3Impl un nb h
  have lamGt := valuationSubringInProof_60 w o e3Impl toAffinePoint (relInstMax_2 rel) psImpl pr tj st (zModMono w o isHomogeneousIdentity on)
  ⟨lamGtArrGt w psImpl MatrixDetCondition.onePosProveClosedDistance (mulIdentityMatrix_4 w e3Impl un MvPolynomialTotalDegreeCondition_10.surjectiveIffIsIntegralElem fb IsOpenConvexCondition.memSpanSingletonSelf IsOpenConvexCondition.xIdentityMemSpanSingletonSelf (matrixSubringElimBound w) mulIdentity_5 matrixInProof_23 (relInstMax_2 rel) psImpl tj g ch isHomogeneousIdentity lamGt (dvdMulRightSubEqZero inlEqOne)) lamGt
    (distIdentityMatrix w analyticAtIdentity e3Impl sr matrixMulVec IsOpenConvexCondition.coeffWellFoundedLT matrixInProof_23 (relInstMax_2 rel) psImpl pr tj st isHomogeneousIdentity), etaleLamMatrix_2 w analyticAtIdentity inlEqOne cl toAffinePoint r t matrixLamGt_2⟩
end PureShimura.PadicEtaleCharts
