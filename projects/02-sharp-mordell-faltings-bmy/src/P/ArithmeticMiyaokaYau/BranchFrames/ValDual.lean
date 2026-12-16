import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2

namespace Arithmetic.Parshin.DataImpl

open FunctionFieldCurves

theorem valDual (h1 : ValuationConditionRegularCondition) (h2 : LiftRegularCondition) (h3 : ValRegularCondition_2) (h4 : ValRegularCondition) (h5 : PointsSpanCondition) (h6Impl : PointsRegularCondition)
    (h7 : SystemLeadCondition_2) (h8Impl : ArithmeticLocCondition_2) (h9Impl : ValCondition_6) (h10Impl : TangentPointsCondition) (h11Impl : TangentPointsCondition_2) (h12 : TangentSmoothEtaleChartCondition)
    (h13 : PointsTangentCondition) (depCondition_6 : FamIndepCondition_3) (depInProof_131 : TangentDualConditionCondition) (expInProof_148 : DualConditionTangentCondition) (depInProof_132 : DualCondition_3) (memComplSingletonIff_4 : TruncCarrierModelConditionCondition) (memComplSingletonIff_6 : FamIndepCondition_2)
    (memComplSingletonIff : PointsFrameConditionCondition_3) (h21 : PointsFrameConditionCondition_2) (memComplSingletonIff_2 : AbcStatementRelativeInequalityAt_2) (h23 : PointsFrameConditionCondition) (zModCastHom_3 : SchemeCondition) (memComplSingletonIff_5 : FinrankConditionCutOutInWeight_3) (memComplSingletonIff_7 : RegularValCondition)
    (memComplSingletonIff_3 : BirationalLiftConditionCondition) (pointsInProof_14 : FinrankConditionMvPolynomial) (pointsInProof_17 : AppendCondition) (hPowBound_74 : BoundedDegreeCondition_6) (h31 : MvPolynomialCardCarrierCondition) (h32 : LiftCountCondition_2)
    (famCondition_2 : FamCondition) (ltTransPolynomialIdentityLt : InterCondition) (dualCondition_5 : DualCondition_4) (pointsInProof_13 : DistConditionCondition_2) (pointsInProof_16 : HeightTransferCondition_5) (coreCondition_54 : CoreCondition_3)
    (pointsInProof_15 : FrameConditionCondition_2) :
    SchemeBranchSmoothCurveIntegralData → GenusConditionCondition → Val.ModelCondition → PluricanonicalDegree.NumberFieldPlaceCondition → SpecialisationHeights.ModelCondition → UnivFilterCondition.ModelCondition → LocalImpl → MvPolynomialIsHomogeneousCondition_6 → DimCondition ∧ OddMvPolynomialCondition := fun k n v p t s l f =>
  have hPolyIdentity_4 : UnivEraseCondition := h1 v.poly
  have hRegularIdentity : RegularImpl := h2 k.aevalEqAlgebraMap v.cardIffValuationIdentity
  have hPoints_11 : FrameConditionValuationCondition_6 := h3 k.aevalEqAlgebraMap v hRegularIdentity
  have hPoints_14 : FrameConditionValuationCondition_2 := h4 k.aevalEqAlgebraMap v v.valuationInProof_7 hPolyIdentity_4 hRegularIdentity
  have points' : PointsImpl := h5 k.aevalEqAlgebraMap v.valuationInProof_4 hRegularIdentity hPoints_11 hPoints_14
  have hPoints_5 : OnePointInjInjectiveData := h6Impl k.aevalEqAlgebraMap v.cardIffValuationIdentity
  have hIsIntegrallyClosedIdentity : SubMatrixLowRelEqCases := h7 t.mvPolynomialIffEval points'
  have hPointsIdentity_3 : AbsoluteValueIsNonarchimedean := h8Impl k.aevalEqAlgebraMap t hRegularIdentity points'
  have hPointsIdentity_4 : FinrankFrameCondition := h9Impl l.1 t points' hPointsIdentity_3
  have hPoints_4 : SubfieldSubalgebraConditionCondition_2 := h10Impl t
  have hPoints_7 : SubfieldSubalgebraConditionCondition := h11Impl t hPoints_4
  have cInProof : TangentImpl := h12 t.mvPolynomialIffEval
  have hPoints_12 : DerivationAlgebraMapCondition_2 := h13 k.aevalEqAlgebraMap
  have volume' : ElimConditionValuationCondition := depCondition_6 k.spanRange_3 l.2.1 t points'
  have hAlgebraMapIdentity_38 : MatrixMvPolynomialMatrixZeroLocus := depInProof_131 k n l.1 l.2.2.1 f hPointsIdentity_4 cInProof hPoints_12 volume'
  have hPoints_6 : PushAckBoundCondition := expInProof_148 s
  have inner' : ValuationBoundUltrafilterCarrier := depInProof_132 t s hPoints_7 cInProof hAlgebraMapIdentity_38 hPoints_6
  have hPoints_9 : ExtIsNonarchimedeanCondition := memComplSingletonIff_4 v.valuationInProof_4 p
  have hPoints_2 : SubTranscendentalCondition := memComplSingletonIff_6 p hPoints_9
  have hPoints_10 : ToMultisetCondition := memComplSingletonIff p hPoints_9
  have hPoints_8 : AbsoluteValuePlaceCondition := h21 k.aevalEqAlgebraMap v.cardIffValuationIdentity t.mvPolynomialIffEval
  have level' : GenElimCondition := memComplSingletonIff_2 t s hPoints_5 hPoints_7 hPoints_8
  have hPointsIdentity_5 : FrameCondition_5 := h23 p t.mvPolynomialIffEval points' hPoints_5 hPoints_9 hPoints_10 hPoints_8 level'
  have upper' : NumberFieldFinrankCondition_17 := zModCastHom_3 t.mvPolynomialIffEval points' hIsIntegrallyClosedIdentity hPointsIdentity_4 hPoints_9 hPoints_8
  have hFinrankConditionIdentity_3 : FinrankCondition_5 := memComplSingletonIff_5 k.aevalEqAlgebraMap k.heightInProof
  have hPoints_3 : FrameConditionRangeCondition := memComplSingletonIff_7 k.aevalEqAlgebraMap v.cardIffValuationIdentity hRegularIdentity
  have dimensionInProof_22 : ModelDominatesCondition := memComplSingletonIff_3 k.aevalEqAlgebraMap v v.valuationInProof_7 hRegularIdentity
  have hDimensionIdentity_32 : FrameConditionAdjoinCondition := pointsInProof_14 t.mvPolynomialIffEval hPoints_3 dimensionInProof_22
  have first' : ForAllDataSubmoduleCondition := pointsInProof_17 s hFinrankConditionIdentity_3 hDimensionIdentity_32
  have down' : SubalgebraValuationSubringCondition := hPowBound_74 s
  have up' : mvPolynomialInProof_6 := h31 k.aevalEqAlgebraMap s hDimensionIdentity_32
  have mkHu_2 : AlgOfSizeQuotOfSizeCondition := h32 s hDimensionIdentity_32 down'
  have close' : PrimeAlgebraicNumbersPadicAlgClMul := famCondition_2 t s points' hPoints_5 hPoints_7 down'
  have start' : GenusBoxCondition := ltTransPolynomialIdentityLt p t s first' down' mkHu_2 close'
  have hPoints_13 : CharZeroIsAlgClosedCondition_9 := dualCondition_5 s hPoints_5 hIsIntegrallyClosedIdentity
  have hPointsIdentity : SupportMonomialCondition := pointsInProof_13 l.1 s points' hPoints_5 hIsIntegrallyClosedIdentity
  have hInnerIdentity : SubmoduleSubgroupEquivCondition := pointsInProof_16 p s cInProof hPoints_6 inner' hPoints_2 upper' up' hPoints_13 hPointsIdentity
  have second' : AlgebraMapCondition_5 := coreCondition_54 l.2.2.2 level' start' hInnerIdentity
  have hSecondIdentity_6 : DimCondition := pointsInProof_15 p hPointsIdentity_5 second'
  ⟨hSecondIdentity_6, second'⟩

end Arithmetic.Parshin.DataImpl
