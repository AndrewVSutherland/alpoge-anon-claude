import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

namespace Arithmetic.Parshin.Loc

open FunctionFieldCurves

theorem valDual (h1 : SpanConditionPointsCondition_6) (h2 : SpanConditionPointsCondition) (h3 : SpanConditionPointsCondition_4) (h4 : SpanConditionPointsCondition_2) (h5 : SpanConditionPointsCondition_5) (h6Impl : ValuationConditionCondition_2)
    (h7 : SpanConditionPointsCondition_3) (h8Impl : SpanCondition_3) (h9Impl : PointsCondition_2) (h10Impl : ArithmeticLocCondition_3) (h11Impl : GenConditionCondition) (h12 : GenConditionCondition_7)
    (h13 : GenConditionCondition_2) (depCondition_6 : GenConditionCondition_5) (depInProof_131 : GenConditionCondition_4) (expInProof_148 : GenConditionCondition_3) (depInProof_132 : GenConditionCondition_6) (memComplSingletonIff_4 : IsAlgClosedToNatCondition)
    (memComplSingletonIff_6 : ArithmeticConditionCondition_40) (memComplSingletonIff : ArithmeticConditionCondition_46) (h21 : ArithmeticConditionCondition_63) (memComplSingletonIff_2 : ArithmeticCondition_41) (h23 : ArithmeticLocCondition_11)
    (zModCastHom_3 : ArithmeticLocCondition_8) (memComplSingletonIff_5 : ArithmeticLocCondition_6) (memComplSingletonIff_7 : LiftConditionCondition_13) (memComplSingletonIff_3 : LiftConditionCondition_15) (pointsInProof_14 : LiftConditionCondition_16) (pointsInProof_17 : FamQuantitativeCondition)
    (hPowBound_74 : LiftCondition_51) (h31 : SpanFinrankConditionCondition_2) (h32 : FactorialConditionMonicCondition) (famCondition_2 : FinrankConditionSpanCondition) (ltTransPolynomialIdentityLt : FinrankConditionCutOutInWeight_3) (dualCondition_5 : SpanFinrankConditionCondition)
    (pointsInProof_13 : ArithmeticLocCondition_5) (pointsInProof_16 : ArithmeticLocCondition_4) (coreCondition_54 : ArithmeticLocCondition_9) (pointsInProof_15 : ArithmeticLocCondition_12) (hOrderBound : SubmoduleCoreCondition)
    (idealInProof_67 : ArithmeticLocCondition_2) (h42 : ArithmeticLocCondition_7) (idealInProof_69 : ArithmeticLocCondition_10) :
    BallEtaleSizedIteratesData → LocalImpl := fun T =>
  have hIdeal_6 : ValuationMatrixCondition_2 := h1
  have detEqMatrix_2 : MatrixCastAddCondition := h2 T.val.pole hIdeal_6
  have hSpanRangeIdentity_2 : ValuationSubmoduleCondition_2 := h3 T.evalEqPow.spanRange_3
  have hIdeal_3 : ValuationMatrixCondition_4 := h4
  have hSpanRangeIdentity : ValuationSubmoduleCondition := h5 T.evalEqPow.spanRange_3 hSpanRangeIdentity_2 hIdeal_3
  have avoid : MvPolynomialTotalDegreeCondition_8 := h6Impl
  have vecMulDiagonalMulOneDiv : PrimesMatrixCondition_2 := h7 T
  have ideal : RangeBoundTopCondition := h8Impl T
  have mean : CastMatrixCondition := h9Impl T ideal
  have mvPolynomialEqTotalDegree : RangeBoundTopCondition_2 := h10Impl T ideal
  have aevalEqPolynomial : PolynomialIdentityCondition := h11Impl T ideal
  have hLocLocalIdentity : ValuationIdentityRedCondition := h12 T
  have findInProof_6 : TailGtRangeBoundCondition_2 := h13 T vecMulDiagonalMulOneDiv ideal aevalEqPolynomial hLocLocalIdentity
  have hLocSkelIdentity_2 : TopIdentitySignIdentityCondition_3 := depCondition_6 T
  have hLocSkelIdentity : RangeBoundGenCondition := depInProof_131 T
  have hGenConditionEqModelSkel : GenCondition_3 := expInProof_148 T hLocSkelIdentity_2 hLocSkelIdentity
  have derivationInProof_25 : ValuationValuationSubringIsLocalData := depInProof_132 T hLocSkelIdentity_2 hLocSkelIdentity hGenConditionEqModelSkel
  have exact : ValuationSubringMvPolynomial := memComplSingletonIff_4 T vecMulDiagonalMulOneDiv ideal mean derivationInProof_25
  have hLocSkelIdentity_3 : RangeBoundEtaleCoordinatesCondition := memComplSingletonIff_6 T
  have hTwoOutIdentity : EtaleCoordinatesTopCondition := memComplSingletonIff T.loc.skel
  have hDropOutIdentity : EtaleCoordinatesCondition_10 := h21 T hTwoOutIdentity
  have short : ElimExpCondition := memComplSingletonIff_2 T hLocSkelIdentity_3 hDropOutIdentity
  have hIdealIdentity_31 : CutOutInWeightGenCondition_2 := h23 T ideal mean
  have hIdeal_2 : CutOutInWeightGenCondition := zModCastHom_3 T
  have hIdeal_5 : EtaleCoordinatesTailGtCondition := memComplSingletonIff_5 T vecMulDiagonalMulOneDiv hIdealIdentity_31 hIdeal_2
  have hIdealIdentity_32 : TopIdentitySignIdentityCondition_2 := memComplSingletonIff_7 T vecMulDiagonalMulOneDiv ideal
  have maxMin_3 : TopIdentitySignIdentityCondition := memComplSingletonIff_3 T vecMulDiagonalMulOneDiv ideal mvPolynomialEqTotalDegree hIdealIdentity_32
  have combine : IdealIdentityRangeBoundCondition := pointsInProof_14 T avoid vecMulDiagonalMulOneDiv ideal findInProof_6 derivationInProof_25
  have pick : IdealBirationalCondition := pointsInProof_17 T vecMulDiagonalMulOneDiv findInProof_6 combine
  have solve : MatrixMvPolynomialCondition_5 := hPowBound_74 T vecMulDiagonalMulOneDiv ideal maxMin_3
  have filterCard : TailGtRangeBoundCondition := h31 T vecMulDiagonalMulOneDiv ideal
  have span : Span := h32 T vecMulDiagonalMulOneDiv ideal pick solve filterCard
  have hIdealIdentity_24 : TailGtGenCondition := famCondition_2 T vecMulDiagonalMulOneDiv ideal mean exact
  have choose : FinrankCondition_5 := ltTransPolynomialIdentityLt T vecMulDiagonalMulOneDiv ideal mean derivationInProof_25 hIdeal_5
  have hNeZeroGt : GenusTailGtCondition := dualCondition_5 T vecMulDiagonalMulOneDiv short span hIdealIdentity_24 choose
  have resSub_3 : RangeBoundExpLenCondition := pointsInProof_13 T hSpanRangeIdentity_2 vecMulDiagonalMulOneDiv mean
  have length : TailGtRangeCondition := pointsInProof_16 T hIdeal_6 vecMulDiagonalMulOneDiv mean
  have hIdeal_4 : GenusConditionMatrixCondition := coreCondition_54 T
  have hResSubIdentity : EtaleCoordinatesExpCondition := pointsInProof_15 T detEqMatrix_2 hSpanRangeIdentity resSub_3 hIdeal_4
  have scale : UltrafilterTendstoAtTopRepData := hOrderBound T hIdeal_4
  have colon : AbsoluteValueIsNonarchimedean := idealInProof_67
  have hDerivationIdentity_15 : GenusConditionGenusCondition := h42 T derivationInProof_25 hIdeal_4 hResSubIdentity
  have hScaleIdentity_2 : OddGenusConditionCondition := idealInProof_69 T vecMulDiagonalMulOneDiv hNeZeroGt length hResSubIdentity scale colon
  ⟨T.val.valuationInProof_13, hIdeal_4, hDerivationIdentity_15, hScaleIdentity_2⟩

end Arithmetic.Parshin.Loc
