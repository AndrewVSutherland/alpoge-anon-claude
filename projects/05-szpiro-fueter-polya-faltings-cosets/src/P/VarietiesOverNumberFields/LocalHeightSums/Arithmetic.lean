module
public import P.VarietiesOverNumberFields.LocalHeightSums.HrestLogDiscr
public import P.VarietiesOverNumberFields.LocalHeightSums.LogDiscrSubmoduleSubfield
public import P.VarietiesOverNumberFields.LocalHeightSums.HKHD

@[expose] public section

namespace Arithmetic.CompleteVarieties
open ArithmeticCondition_57

theorem arithmeticInProof_155 : ArithmeticCondition_57 := fun _ hW hU hS =>
  ⟨fun h =>
    ⟨hrestLogDiscr hW hU hS h, logDiscrSubmoduleSubfield_2 hW hU hS h⟩,
    hKHD⟩

end Arithmetic.CompleteVarieties
