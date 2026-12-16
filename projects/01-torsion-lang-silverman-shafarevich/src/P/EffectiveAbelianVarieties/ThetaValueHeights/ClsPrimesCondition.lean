import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities

namespace ExplicitAbelianVarieties.ThetaHeights

structure ClsPrimesCondition : Prop where
  valuationIdentityEquivFin : SubmoduleSpanCondition_11
  spanMemMap : SubmoduleSpanCondition_11 → RealConditionCondition
  zeroMemAddSubCancelMap : SubmoduleSpanCondition_11 → AddSubgroupActionCondition
  spanEmbMap : SubmoduleSpanCondition_11 → RealConditionCondition → AddSubgroupActionCondition → RealConditionCondition_5
  subfieldInProof_32 : EvenValuationIdentityCondition
  subalgebraMatrixHeight : NumberFieldLogHeightCondition_9
  compare : SubmoduleSpanCondition_11 → DepMatrixCondition
  valueNonnegMap : AddSubgroupActionCondition → NumberFieldLogHeightCondition_9 → DepMatrixCondition → IndexAddSubgroupCondition
  computableCondition : RealConditionCondition → AddSubgroupActionCondition → EvenValuationIdentityCondition → IndexAddSubgroupCondition → ComputableCondition_5
  retractSumIdentity : RealCondition_5
  latticeUnfoldMap : RealConditionCondition → AddSubgroupActionCondition → RealConditionCondition_5 → EvenLatticeConditionCondition
  linearIntegral_2 : RealCondition_6
  fourLtOfLtOfLe : MatrixNumberFieldCondition_3
  formComapBoundMap : AddSubgroupActionCondition → EvenValuationIdentityCondition → IndexAddSubgroupCondition → EvenFactorialCondition
  algIsAlgebraic : PrimeMatrixCondition_11
  natDenominatorInProof : NumberFieldLogCondition_7
  uniqueFieldMap : AddSubgroupActionCondition → EvenValuationIdentityCondition → IndexAddSubgroupCondition → MatrixNumberFieldCondition_3 → EvenFactorialCondition → PrimeMatrixCondition_11 → NumberFieldLogCondition_7 →
    IndexLatticeConditionCondition
  computableCondition_13 : IndexAddSubgroupCondition → ComputableCondition_5 → EvenLatticeConditionCondition → RealCondition_6 → IndexLatticeConditionCondition → IndexHcoeffHnormCondition
  topInt : SubmoduleEvenCondition
  cardBound : SubmoduleEvenCondition → UnivFilterCondition
  inside : SubmoduleEvenCondition → RealRangeCondition
  neZeroKer : RealCondition
  periodLatticeIff : RealCondition_3
  twoNeZeroEvenTwoMap : SubmoduleSpanCondition_11 → RealConditionCondition → AddSubgroupActionCondition → RealCondition_4
  pointFractionRing : RealCondition_4 → IsAlgClosedValuationCondition
  liftLawMap : RealCondition_4 → RingHomOpensCondition
  lawMatrix : GrpCoverCondition
  submoduleMatrixMem : PrimeAsIdealCondition
  infinitePlaceHy : AbelianSettingSiegelCondition
  parEven : MatrixNumberFieldCondition
  uniformMordellCountSharpEqRoot : AddSubgroupActionCondition → EvenValuationIdentityCondition → NumberFieldLogHeightCondition_9 → DepMatrixCondition → IndexAddSubgroupCondition → RealCondition → RealCondition_3 → RealCondition_4 →
    IsAlgClosedValuationCondition → MatrixNumberFieldCondition → AbelianSetting.GroundNumberFieldCondition_9
  named : AbelianSetting.GroundNumberFieldCondition_9 → NumberFieldLogHeightCondition_9 → IndexAddSubgroupCondition → ComputableCondition_5 → RealCondition_5 → NumberFieldLogCondition_7 → IndexHcoeffHnormCondition →
    UnivFilterCondition → RealRangeCondition → RealCondition → RealCondition_3 → RealCondition_4 → IsAlgClosedValuationCondition → RingHomOpensCondition → GrpCoverCondition → PrimeAsIdealCondition →
    AbelianSettingSiegelCondition → ExplicitInequalitiesImpl
  sizes : PairFilterLogUpdateCommData
  monotone : RealCondition_7

theorem ClsPrimesCondition.soundGood (h : ClsPrimesCondition) : CMFieldPropertiesRangeSumCondition :=
  have ex := h.spanMemMap h.valuationIdentityEquivFin
  have un := h.zeroMemAddSubCancelMap h.valuationIdentityEquivFin
  have co := h.compare h.valuationIdentityEquivFin
  have powIdentity_6 := h.valueNonnegMap un h.subalgebraMatrixHeight co
  have pa := h.computableCondition ex un h.subfieldInProof_32 powIdentity_6
  have starIdentity_2 := h.twoNeZeroEvenTwoMap h.valuationIdentityEquivFin ex un
  have wo := h.uniformMordellCountSharpEqRoot un h.subfieldInProof_32 h.subalgebraMatrixHeight co powIdentity_6 h.neZeroKer h.periodLatticeIff starIdentity_2 (h.pointFractionRing starIdentity_2) h.parEven
  ⟨wo, h.named wo h.subalgebraMatrixHeight powIdentity_6 pa h.retractSumIdentity h.natDenominatorInProof
    (h.computableCondition_13 powIdentity_6 pa (h.latticeUnfoldMap ex un (h.spanEmbMap h.valuationIdentityEquivFin ex un)) h.linearIntegral_2
      (h.uniqueFieldMap un h.subfieldInProof_32 powIdentity_6 h.fourLtOfLtOfLe (h.formComapBoundMap un h.subfieldInProof_32 powIdentity_6) h.algIsAlgebraic h.natDenominatorInProof))
    (h.cardBound h.topInt) (h.inside h.topInt) h.neZeroKer h.periodLatticeIff starIdentity_2 (h.pointFractionRing starIdentity_2) (h.liftLawMap starIdentity_2)
    h.lawMatrix h.submoduleMatrixMem h.infinitePlaceHy, h.sizes, h.monotone⟩

end ExplicitAbelianVarieties.ThetaHeights
