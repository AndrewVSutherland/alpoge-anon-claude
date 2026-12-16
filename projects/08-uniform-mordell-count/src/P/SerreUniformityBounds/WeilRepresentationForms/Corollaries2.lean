module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition
public import P.SerreUniformityBounds.WeilRepresentationForms.OutPrime2
public import P.SerreUniformityBounds.WeilRepresentationForms.HmarkedModularGroup
public import P.SerreUniformityBounds.WeilRepresentationForms.ZModValLt
public import P.SerreUniformityBounds.WeilRepresentationForms.ImPos
public import P.SerreUniformityBounds.WeilRepresentationForms.PrimeZModCondition36Term
public import P.SerreUniformityBounds.WeilRepresentationForms.FieldSimp
public import P.SerreUniformityBounds.WeilRepresentationForms.LtOfLtOfLeImPos
public import P.SerreUniformityBounds.WeilRepresentationForms.PBound

@[expose] public section

namespace Corollaries

open Arithmetic.Variants.ModularFormHeights

theorem corollariesInProof_173 : Corollaries.PrimeZModCondition_8 :=
  pBound_5
    (imPos outPrime_36 hmarkedModularGroup zModValLt)
    (ltOfLtOfLeImPos zModSummable fieldSimpInProof_3 hmarkedModularGroup)

end Corollaries
