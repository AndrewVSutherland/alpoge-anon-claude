import P.MilnorWoodMethod.NormalCrossingCharts.TopologicalSpaceTowerConstants2

namespace Arithmetic.MilnorWood.CoeffCondition
open Order CoversAndRothBounds

def ModelConditionCondition_47 : Prop := ModelCondition → TopologicalSpaceMeromorphicAt

def ModelConditionCondition_86 : Prop := ModelCondition → TopologicalSpaceMulActionCondition_8 → TopologicalSpaceMulActionCondition_10 → TopologicalSpaceMulActionCondition_13

def ModelConditionCondition_76 : Prop := ModelCondition → TopologicalSpaceMulActionCondition_8 → TopologicalSpaceAevalIdentity → TopologicalSpaceMulActionCondition_13 → TopologicalSpaceMulActionCondition_15

def ModelConditionCondition_78 : Prop := ModelCondition → TopologicalSpaceMulActionCondition_2 → ProjectiveVarietiesCondition_2 → TopologicalSpaceMulActionCondition_7 → TopologicalSpaceMulActionCondition_8 → NumberFieldMvPolynomialCondition_18 → TopologicalSpaceMulActionCondition_15 → TopologicalSpaceMulActionCondition_16

def ModelConditionCondition_95 : Prop := ModelCondition → TopologicalSpaceMulActionCondition_11 → ConeConeCondition → TopologicalSpaceMulActionCondition_16 → TopologicalSpaceMulActionCondition_12

def OrderCondition_7 : Prop := ModelCondition → NumberFieldFinrankCondition_3 → MvPolynomialSpaceCondition → Order.ContinuousDifferentiableAtCondition → IntermediateFieldFiniteDimensional_4 → TopologicalSpaceTowerConstants_9

def FilterConditionCondition_19 : Prop := ModelCondition → TopologicalSpaceMulActionCondition_3 → FilterCondition → IntermediateFieldFiniteDimensional_4 → TopologicalSpaceMeromorphicAt → TopologicalSpaceMulActionCondition_12 → TopologicalSpaceTowerConstants_9 → TopologicalSpaceTowerConstants_7

def ModelConditionCondition_36 : Prop := ModelCondition → TopologicalSpaceMeromorphicAt → TopologicalSpaceTowerConstants_6

def ArithmeticCoeffConditionCondition_3 : Prop := TopologicalSpaceMulActionCondition → TopologicalSpaceMulActionCondition_6 → TopologicalSpaceMulActionCondition_4

def ArithmeticCoeffConditionCondition : Prop := TopologicalSpaceMulActionCondition_4 → TopologicalSpaceIsCoveringMap → TopologicalSpaceMulActionCondition_9

def ModelConditionCondition_85 : Prop := ModelCondition → TopologicalSpaceMeromorphicAt → TopologicalSpaceSpaceCondition_10

def ModelConditionCondition_75 : Prop := ModelCondition → TopologicalSpaceMeromorphicAt → TopologicalSpaceElimCondition_2

def ArithmeticCoeffConditionCondition_2 : Prop := TopologicalSpaceMulActionCondition_9 → TopologicalSpaceSpaceCondition_10 → TopologicalSpaceTowerConstants_10

def ArithmeticCoeffConditionCondition_4 : Prop := IntermediateFieldFiniteDimensional_4 → TopologicalSpaceSpaceCondition_10 → TopologicalSpaceElimCondition_2 → TopologicalSpaceTowerConstants_10 → TopologicalSpaceTowerConstants_4

def ModelConditionCondition_35 : Prop := ModelCondition → TopologicalSpaceCoeffCondition → TopologicalSpaceContinuousOn_2 → IntermediateFieldFiniteDimensional_4 → TopologicalSpaceMulActionCondition_9 → TopologicalSpaceSpaceCondition_10 → TopologicalSpaceTowerConstants_5

structure BirationalData : Prop where
  logBound_18 : IntermediateFieldFiniteDimensional_4
  orderInProof : ModelConditionCondition_47
  orderInProof_16 : ModelConditionCondition_86
  orderInProof_25 : ModelConditionCondition_76
  orderInProof_13 : ModelConditionCondition_78
  orderInProof_28 : ModelConditionCondition_95
  orderCondition : OrderCondition_7
  orderInProof_20 : FilterConditionCondition_19
  orderInProof_27 : ModelConditionCondition_36
  orderInProof_18 : TopologicalSpaceMulActionCondition_6
  nestedInProof_9 : ArithmeticCoeffConditionCondition_3
  nestedInProof_8 : TopologicalSpaceIsCoveringMap
  orderInProof_6 : ArithmeticCoeffConditionCondition
  orderInProof_5 : ModelConditionCondition_85
  orderInProof_12 : ModelConditionCondition_75
  orderInProof_10 : ArithmeticCoeffConditionCondition_2
  orderInProof_21 : ArithmeticCoeffConditionCondition_4
  orderInProof_29 : ModelConditionCondition_35

structure LevelBoundValuationIdentityOrderData : Prop where
  level : IntermediateFieldFiniteDimensional_4
  constantCoeffEqAlgebraMap : TopologicalSpaceMeromorphicAt
  bound : TopologicalSpaceTowerConstants_7
  cocyclesInProof : TopologicalSpaceTowerConstants_6
  valuationIdentity_19 : TopologicalSpaceTowerConstants_4
  rangeMemNonunits : TopologicalSpaceTowerConstants_5
  orderInProof_22 : TopologicalSpaceMulActionCondition_4
  family : TopologicalSpaceIsCoveringMap

theorem orderNormFinrank (bGt : ModelCondition) (o : Order.BirationalData) (orderInProof_37 : TopologicalSpaceCoeffCondition) (orderInProof_36 : TopologicalSpaceContinuousOn_2)
    (h : BirationalData) : LevelBoundValuationIdentityOrderData := by
  have nestedInProof_7 : Order.TopologicalSpaceMulActionCondition := o.nestedInProof_7
  have normalFormInProof_17 : Order.DifferentiableOnCondition_2 := o.normalFormInProof_17
  have normFinrank : Order.NormedAddCommGroupInnerProduct_24 := o.normFinrank
  have normalFormInProof_18 : Order.ContDiffOnLogCondition_3 := o.normalFormInProof_18 normalFormInProof_17 normFinrank
  have normalFormInProof_13 : Order.HasSumCondition := o.normalFormInProof_13
  have normalFormInProof_20 : Order.ContDiffOnLogCondition := o.normalFormInProof_20 normalFormInProof_18 normalFormInProof_13
  have normalFormInProof_21 : Order.ContDiffOnIntegrableOnCondition := o.normalFormInProof_21 bGt
  have normalFormInProof_11 : Order.ContDiffOnOInclusionCondition := o.normalFormInProof_11
  have mass : Order.SubalgebraCondition_4 := o.mass normalFormInProof_21 normalFormInProof_11
  have normalFormInProof_10 : Order.ContinuousOnIntegrableOnCondition := o.normalFormInProof_10
  have rangeInProof_9 : Order.NumberFieldMvPolynomialCondition_18 := o.rangeInProof_9 normalFormInProof_21 mass normalFormInProof_10
  have normalFormInProof_5 : Order.TopologicalSpaceNcardCondition := o.normalFormInProof_5
  have partition : Order.FrameGenusCondition_2 := o.partition
  have normalFormInProof_15 : Order.SpaceFilterCondition := o.normalFormInProof_15 bGt
  have normalFormInProof_14 : Order.MeasurableSpaceMeasureCondition_5 := o.normalFormInProof_14
  have lamCondition_5 : Order.TopologicalSpaceMulActionCondition_3 := o.lamCondition_5 bGt
  have corollariesInProof_12 : Order.NumberFieldFinrankCondition_3 := o.corollariesInProof_12 bGt
  have signIdentityMatrix : Order.MvPolynomialSpaceCondition := o.signIdentityMatrix bGt normalFormInProof_14
  have limit : Order.ContinuousDifferentiableAtCondition := o.limit bGt lamCondition_5 normalFormInProof_15
  have specIdentity : Order.FilterCondition := o.specIdentity bGt lamCondition_5
  have normalFormInProof_16 : Order.TopologicalSpaceMulActionCondition_2 := o.normalFormInProof_16 bGt lamCondition_5
  have normalFormInProof_6 : Order.TopologicalSpaceMulActionCondition_11 := o.normalFormInProof_6 bGt normalFormInProof_16 normalFormInProof_17 normalFormInProof_5
  have shrink : Order.ConeConeCondition := o.shrink bGt
  have gauge : Order.ProjectiveVarietiesCondition_2 := o.gauge bGt normalFormInProof_16 normalFormInProof_20 partition
  have connection : Order.TopologicalSpaceMulActionCondition_7 := o.connection normalFormInProof_16 normalFormInProof_20
  have normalFormInProof_8 : Order.TopologicalSpaceMulActionCondition_8 := o.normalFormInProof_8 bGt normalFormInProof_16
  have posDefInProof_3 : Order.TopologicalSpaceMulActionCondition_10 := o.posDefInProof_3 bGt normalFormInProof_16 normalFormInProof_8
  have normalFormInProof_7 : Order.TopologicalSpaceAevalIdentity := o.normalFormInProof_7
  have logBound_18 : IntermediateFieldFiniteDimensional_4 := h.logBound_18
  have orderInProof : TopologicalSpaceMeromorphicAt := h.orderInProof bGt
  have orderInProof_16 : TopologicalSpaceMulActionCondition_13 := h.orderInProof_16 bGt normalFormInProof_8 posDefInProof_3
  have orderInProof_25 : TopologicalSpaceMulActionCondition_15 := h.orderInProof_25 bGt normalFormInProof_8 normalFormInProof_7 orderInProof_16
  have orderInProof_13 : TopologicalSpaceMulActionCondition_16 := h.orderInProof_13 bGt normalFormInProof_16 gauge connection normalFormInProof_8 rangeInProof_9 orderInProof_25
  have orderInProof_28 : TopologicalSpaceMulActionCondition_12 := h.orderInProof_28 bGt normalFormInProof_6 shrink orderInProof_13
  have orderCondition : TopologicalSpaceTowerConstants_9 := h.orderCondition bGt corollariesInProof_12 signIdentityMatrix limit logBound_18
  have orderInProof_20 : TopologicalSpaceTowerConstants_7 := h.orderInProof_20 bGt lamCondition_5 specIdentity logBound_18 orderInProof orderInProof_28 orderCondition
  have orderInProof_27 : TopologicalSpaceTowerConstants_6 := h.orderInProof_27 bGt orderInProof
  have orderInProof_18 : TopologicalSpaceMulActionCondition_6 := h.orderInProof_18
  have nestedInProof_9 : TopologicalSpaceMulActionCondition_4 := h.nestedInProof_9 nestedInProof_7 orderInProof_18
  have nestedInProof_8 : TopologicalSpaceIsCoveringMap := h.nestedInProof_8
  have orderInProof_6 : TopologicalSpaceMulActionCondition_9 := h.orderInProof_6 nestedInProof_9 nestedInProof_8
  have orderInProof_5 : TopologicalSpaceSpaceCondition_10 := h.orderInProof_5 bGt orderInProof
  have orderInProof_12 : TopologicalSpaceElimCondition_2 := h.orderInProof_12 bGt orderInProof
  have orderInProof_10 : TopologicalSpaceTowerConstants_10 := h.orderInProof_10 orderInProof_6 orderInProof_5
  have orderInProof_21 : TopologicalSpaceTowerConstants_4 := h.orderInProof_21 logBound_18 orderInProof_5 orderInProof_12 orderInProof_10
  have orderInProof_29 : TopologicalSpaceTowerConstants_5 := h.orderInProof_29 bGt orderInProof_37 orderInProof_36 logBound_18 orderInProof_6 orderInProof_5
  exact ⟨logBound_18, orderInProof, orderInProof_20, orderInProof_27, orderInProof_21, orderInProof_29, nestedInProof_9, nestedInProof_8⟩

end Arithmetic.MilnorWood.CoeffCondition
