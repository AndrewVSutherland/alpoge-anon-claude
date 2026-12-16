module
public import P.SmallPlaneModels.ReducedLatticeBases.HlowerEqHspan
public import P.SmallPlaneModels.ReducedLatticeBases.FinrankRange
public import P.SmallPlaneModels.ReducedLatticeBases.HcomapOneLeCast
public import P.SmallPlaneModels.ReducedLatticeBases.BiUnionRepr
public import P.SmallPlaneModels.ReducedLatticeBases.CRepr
public import P.SmallPlaneModels.ReducedLatticeBases.LamDiscr
public import P.SmallPlaneModels.ReducedLatticeBases.FractionalIdealMultipliers
public import P.SmallPlaneModels.ReducedLatticeBases.IsIntegralRepr
public import P.SmallPlaneModels.ReducedLatticeBases.HbHlift
public import P.SmallPlaneModels.ReducedLatticeBases.LamSubMem
public import P.SmallPlaneModels.ReducedLatticeBases.SubmoduleSpanYBound
public import P.SmallPlaneModels.ReducedLatticeBases.InfinitePlaceToNNReal
public import P.SmallPlaneModels.ReducedLatticeBases.MixedSpaceSubmodule
public import P.SmallPlaneModels.ReducedLatticeBases.RangeCondition
public import P.SmallPlaneModels.ReducedLatticeBases.EmbeddingInfinitePlace
public import P.SmallPlaneModels.ReducedLatticeBases.HspanFinBasis
public import P.SmallPlaneModels.ReducedLatticeBases.DiscrNatAbs
public import P.SmallPlaneModels.ReducedLatticeBases.CastNeZeroHouse

@[expose] public section

namespace Arithmetic.CurveReduction.MatrixPosDefCondition_2

theorem prodGt_7 : NumberFieldFractionalIdealCondition_3 := infinitePlaceToNNReal

theorem finrankRangeRangeCondition : NumberFieldFinrankCondition_177 :=
  discrNatAbs_3 discrNatAbs mixedSpaceSubmodule
    embeddingInfinitePlace finrankRange
    castNeZeroHouse rangeCondition_4

theorem lamDiscrHbHlift : NormedAddCommGroupInnerProduct_5 :=
  hlowerEqHspan infinitePlaceToNNReal finrankRangeRangeCondition biUnionRepr hspanFinBasis
    fractionalIdealMultipliers lamDiscr submoduleSpanYBound lamSubMem
    hbHlift lamC isIntegralRepr hcomapOneLeCast

end Arithmetic.CurveReduction.MatrixPosDefCondition_2
