import P.ArithmeticMiyaokaYau.WronskianConditions.EtaleCoordinatesTopIdentityCondition
import P.ArithmeticMiyaokaYau.WronskianConditions.Done

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem poleSpanRangeMap : BallEtaleSizedIteratesData → GenusConditionCondition_5 := fun T =>
have hIdeal_6 : ValuationMatrixCondition_2 := aevalIdentityUniv_2
  have detEqMatrix_2 : MatrixCastAddCondition := mvPolynomialHMdef T.val.pole hIdeal_6
  have hSpanRangeIdentity_2 : ValuationSubmoduleCondition_2 := univInProof_7 T.evalEqPow.spanRange_3
  have hIdeal_3 : ValuationMatrixCondition_4 := valuationSubringIsLocalRing
  have hSpanRangeIdentity : ValuationSubmoduleCondition := hWHspan T.evalEqPow.spanRange_3 hSpanRangeIdentity_2 hIdeal_3
  have avoid : MvPolynomialTotalDegreeCondition_8 := meanIsAlgClosed
  have vecMulDiagonalMulOneDiv : PrimesMatrixCondition_2 := locFill T
  have ideal : RangeBoundTopCondition := idealMvPolynomial_20 T
  have mean : CastMatrixCondition := pointsCondition T ideal
  have mvPolynomialEqTotalDegree : RangeBoundTopCondition_2 := zeroMem T ideal
  have aevalEqPolynomial : PolynomialIdentityCondition := formLoc T ideal
  have hLocLocalIdentity : ValuationIdentityRedCondition := locLocal T
  have findInProof_6 : TailGtRangeBoundCondition_2 := locFill_2 T vecMulDiagonalMulOneDiv ideal aevalEqPolynomial hLocLocalIdentity
  have hLocSkelIdentity_2 : TopIdentitySignIdentityCondition_3 := locSkel_3 T
  have hLocSkelIdentity : RangeBoundGenCondition := locSkel_2 T
  have hGenConditionEqModelSkel : GenCondition_3 := modelSkel T hLocSkelIdentity_2 hLocSkelIdentity
  have derivationInProof_25 : ValuationValuationSubringIsLocalData := locSkel_4 T hLocSkelIdentity_2 hLocSkelIdentity hGenConditionEqModelSkel
  have exact : ValuationSubringMvPolynomial := preMemFilter T vecMulDiagonalMulOneDiv ideal mean derivationInProof_25
  have hLocSkelIdentity_3 : RangeBoundEtaleCoordinatesCondition := locSkel T
  have hTwoOutIdentity : EtaleCoordinatesTopCondition := twoOut T.loc.skel
  have hDropOutIdentity : EtaleCoordinatesCondition_10 := dropOut T hTwoOutIdentity
  have short : ElimExpCondition := finrankGenus T hLocSkelIdentity_3 hDropOutIdentity
  have hIdealIdentity_31 : CutOutInWeightGenCondition_2 := hMRangeBound T ideal mean
  have hIdeal_2 : CutOutInWeightGenCondition := zeroLeTransLt T
  have hIdeal_5 : EtaleCoordinatesTailGtCondition := integerArithmeticCondition T vecMulDiagonalMulOneDiv hIdealIdentity_31 hIdeal_2
  have hIdealIdentity_32 : TopIdentitySignIdentityCondition_2 := spanRangeMean T vecMulDiagonalMulOneDiv ideal
  have maxMin_3 : TopIdentitySignIdentityCondition := primrecSuccSpanRange T vecMulDiagonalMulOneDiv ideal mvPolynomialEqTotalDegree hIdealIdentity_32
  have combine : IdealIdentityRangeBoundCondition := preIdealIdentity T avoid vecMulDiagonalMulOneDiv ideal findInProof_6 derivationInProof_25
  have pick : IdealBirationalCondition := preLoc T vecMulDiagonalMulOneDiv findInProof_6 combine
  have solve : MatrixMvPolynomialCondition_5 := hcardMvPolynomial T vecMulDiagonalMulOneDiv ideal maxMin_3
  have filterCard : TailGtRangeBoundCondition := submonoidInProof_15 T vecMulDiagonalMulOneDiv ideal
  have span : Span := hGGHspan T vecMulDiagonalMulOneDiv ideal pick solve filterCard
  have hIdealIdentity_24 : TailGtGenCondition := hgPre T vecMulDiagonalMulOneDiv ideal mean exact
  have resSub_3 : RangeBoundExpLenCondition := locFill_3 T hSpanRangeIdentity_2 vecMulDiagonalMulOneDiv mean
  have hIdeal_4 : GenusConditionMatrixCondition := charZeroValuation T
  have hResSubIdentity : EtaleCoordinatesExpCondition := modelPre T detEqMatrix_2 hSpanRangeIdentity resSub_3 hIdeal_4
  have scale : UltrafilterTendstoAtTopRepData := arithmeticInProof_25 T hIdeal_4
  have colon : AbsoluteValueIsNonarchimedean := hprodDerivIdealSheafIteratePowLe
  have wide : EtaleCoordinatesTopIdentityCondition_2 := rangeBoundMemFilter T derivationInProof_25 hIdeal_5 hResSubIdentity
  ⟨T.val.valuationInProof_13, hIdeal_4, familyPole T hIdeal_4 wide, dimHm T hIdeal_6 vecMulDiagonalMulOneDiv (meanInProof T vecMulDiagonalMulOneDiv ideal mean exact)
    short span hIdealIdentity_24 hIdeal_4 scale colon wide⟩

end Arithmetic.Parshin.Loc
