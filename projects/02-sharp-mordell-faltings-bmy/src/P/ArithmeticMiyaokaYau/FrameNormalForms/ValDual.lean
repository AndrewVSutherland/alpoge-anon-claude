import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

namespace Arithmetic.Parshin.SpecialisationHeights

open FunctionFieldCurves

theorem valDual (h1 : SpanCondition_6) (h2 : SpanCondition_4) (h3 : SpanValCondition) (h4 : FactorialConditionMonicCondition) (h5 : ArithmeticEffectiveFormCondition_8) (h6Impl : ValValuationConditionCondition)
    (h7 : ArithmeticEffectiveFormCondition_6) (h8Impl : ArithmeticEffectiveFormCondition_7) (h9Impl : LamConditionSubConditionCondition) (h10Impl : ValValuationConditionCondition_2) (h11Impl : IntegralCoreConditionCondition) (h12 : LiftSpanCondition)
    (h13 : CoreCondition_2) (depCondition_6 : FilterConditionCondition) (depInProof_131 : AlgebraicDualCondition_2) (expInProof_148 : AlgebraicDualCondition_3) (depInProof_132 : AlgebraicDualCondition) (memComplSingletonIff_4 : DualHeightTransferCondition)
    (memComplSingletonIff_6 : LiftConeConditionCondition_2) (memComplSingletonIff : HeightTransferAvoidsCentersCondition) (h21 : HeightTransferCondition) (memComplSingletonIff_2 : AvoidsCentersCondition_4) (h23 : AvoidsCentersCondition) :
    NormValuationMeanVData → NodalReduction.IsAlgebraicValuationCondition_2 → Val.ModelCondition → PluricanonicalDegree.NumberFieldPlaceCondition → ModuliHeights.Dual → ModelCondition := fun a e v p d =>
  have normIdentity_20 : TruncCarrier := h1
  have hNormIdentityIdentity_5 : NumberFieldFinrankCondition_16 := h2 normIdentity_20
  have hNormIdentityIdentity_6 : SubmatrixDetIdealMembershipCondition := h3 normIdentity_20
  have hSumIdentityIdentity_2 : Span := h4 normIdentity_20
  have hH5Identity : PullAlgLamProjData := h5
  have hCompare_2 : MaxGenCondition := h6Impl
  have hCompare_3 : PullLamAtomProjData := h7 hCompare_2
  have hCompare : PullLamLogProjData := h8Impl hCompare_2 hCompare_3
  have hCompare_7 : MatrixLamCondition := h9Impl hH5Identity hCompare_3
  have hPolyIdentity_3 : ValuationAlgebraMapCondition_5 := h10Impl e v.metricStrictBound v.poly
  have hCompare_9 : IsDomainUniqueFactorizationMonoid_2 := h11Impl
  have hIntegralIdentity_4 : Integral := h12 hPolyIdentity_3 hCompare_9
  have bound' : NumberFieldFinrankCondition_5 := h13
  have compare' : DepMatrixCondition := depCondition_6 hCompare_2 hIntegralIdentity_4 bound'
  have hAlgebraicIdentity : AlgebraicImpl := depInProof_131
  have hCompareIdentity_2 : HyperbolicUniformPointsCondition := expInProof_148 p hCompare_2 compare'
  have hCompare_6 : ArithmeticCondition_177 := depInProof_132 p hAlgebraicIdentity hCompareIdentity_2
  have hCompare_8 : ArithmeticLocCondition := memComplSingletonIff_4 a hCompare_2
  have sections' : PrimeSubfieldCondition_3 := memComplSingletonIff_6 a d hCompare_2 hCompare_8
  have hCompare_5 : GenLogCondition := memComplSingletonIff p
  have polynomialLePow_2 : HeightTransferImpl := h21 a hCompareIdentity_2 hCompare_8 sections' hCompare_5
  have hCompare_4 : PolynomialAevalCondition_2 := memComplSingletonIff_2 p
  have hClearSIdentity : AvoidsCenters := h23 p hCompare_2 hCompare_6 hCompare_4
  ⟨normIdentity_20, hNormIdentityIdentity_5, hNormIdentityIdentity_6, hSumIdentityIdentity_2, hH5Identity, hCompare_3, hCompare, hCompare_7, hCompare_6, hCompare_8, hCompare_5, polynomialLePow_2, hClearSIdentity⟩

end Arithmetic.Parshin.SpecialisationHeights
