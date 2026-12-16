module
public import P.SerreUniformityBounds.WeilRepresentationForms.DetDistinct2
public import P.SerreUniformityBounds.WeilRepresentationForms.AdjugateEmptyVal
public import P.SerreUniformityBounds.WeilRepresentationForms.ZModTwoNeZero
public import P.SerreUniformityBounds.WeilRepresentationForms.SqAddSqZMod
public import P.SerreUniformityBounds.WeilRepresentationForms.LamSubmoduleZMod
public import P.SerreUniformityBounds.WeilRepresentationForms.ZModBiUnion
public import P.SerreUniformityBounds.WeilRepresentationForms.HgRoot
public import P.SerreUniformityBounds.WeilRepresentationForms.HcardFilter
public import P.SerreUniformityBounds.WeilRepresentationForms.DotProductCommSmulDotProduct

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries

theorem hspanBDistinctHgRoot (h : PrimeAddCharCondition) : PrimeAddCharCondition_2 :=
  hspanBDistinct zModTwoNeZero
    (zModBiUnion zModSqAddSq lamSubmoduleZMod)
    (hgRoot hgHs) (hcardFilter h)

theorem detDistinct_10 : CorollariesCondition_41 :=
  fun h => detDistinct_3 (hspanBDistinctHgRoot h)

end Arithmetic.Variants.ModularFormHeights
