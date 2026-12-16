module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition
public import P.SerreUniformityBounds.WeilRepresentationForms.HcardFilter
public import P.SerreUniformityBounds.WeilRepresentationForms.DotProductCommSmulDotProduct
public import P.SerreUniformityBounds.WeilRepresentationForms.DetDistinct2
public import P.SerreUniformityBounds.WeilRepresentationForms.ZModBiUnion
public import P.SerreUniformityBounds.WeilRepresentationForms.LamSubmoduleZMod
public import P.SerreUniformityBounds.WeilRepresentationForms.SqAddSqZMod
public import P.SerreUniformityBounds.WeilRepresentationForms.AdjugateEmptyVal
public import P.SerreUniformityBounds.WeilRepresentationForms.ZModTwoNeZero
public import P.SerreUniformityBounds.WeilRepresentationForms.HgRoot

@[expose] public section

namespace Corollaries

open Arithmetic.Variants.ModularFormHeights

theorem hspanBDistinctHcardFilter : CorollariesCondition_41 := fun argumentInProof_50 =>
  detDistinct_3 <| hspanBDistinct zModTwoNeZero
    (zModBiUnion zModSqAddSq lamSubmoduleZMod)
    (hgRoot hgHs) (hcardFilter argumentInProof_50)

end Corollaries
