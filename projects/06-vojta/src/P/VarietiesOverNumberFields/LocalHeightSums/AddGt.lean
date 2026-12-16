import P.VarietiesOverNumberFields.LogWronskianCovers.AdjoinRange
import P.VarietiesOverNumberFields.LocalHeightSums.NumberFieldDimCondition

namespace Arithmetic.TowerBounds
open Arithmetic.V.SharpForm

theorem addGt_81 : NumberFieldDimCondition_7 fiveExponentials (fun g j d => threeFold (g + d) j) fun g j d L => L + threeFold (g + d) j :=
  errInProof_3 adjoinRange.2 adjoinRange_12

end Arithmetic.TowerBounds
