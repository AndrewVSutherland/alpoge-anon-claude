module
public import P.FaltingsHeightBounds.SiegelReduction.HspanEqZeroOrPos
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.CastToBlocks
public import P.FaltingsHeightBounds.SiegelReduction.DifferentiableExpTsumCongr
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.IdxUnitAddTorus
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem arithmeticAbelianHeights_17 : SymplecticGroupToEmbeddingCondition :=
  hspanEqZeroOrPos castToBlocks_2 differentiableExpTsumCongr
    haNe lamBoundAlgebraMap

end Arithmetic.AbelianHeights
