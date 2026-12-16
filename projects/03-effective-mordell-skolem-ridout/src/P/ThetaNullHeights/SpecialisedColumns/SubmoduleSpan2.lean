module
public import P.ThetaNullHeights.SpecialisedColumns.RelHclosed
public import P.ThetaNullHeights.SpecialisedColumns.SubalgebraSubsetAdjoin
public import P.ThetaNullHeights.SpecialisedColumns.SubmoduleSpan
public import P.ThetaNullHeights.SpecialisedColumns.NeZeroTotalDegree

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

public theorem submoduleSpanInProof_20 : CharZeroRelCondition :=
  CharZeroRelCondition.relHclosed CharZeroRelCondition.subalgebraSubsetAdjoin CharZeroRelCondition.submoduleSpanInProof_17
    CharZeroRelCondition.neZeroTotalDegree

end Arithmetic.AbelianHeights.ThetaNullHeight
