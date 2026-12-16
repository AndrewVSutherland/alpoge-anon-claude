import P.VarietiesOverNumberFields.LogWronskianCovers.LogCondition
import P.VarietiesOverNumberFields.LocalHeightSums.NumberFieldDimCondition

namespace Arithmetic.TowerBounds
open Arithmetic.V.SharpForm

theorem logGt_11 : NumberFieldDimCondition_7 fiveExponentials (fun g j _ => threeFold g j) fun g j d L =>
    threeFold g j * (d * (1 + Real.log d) ^ threeFold g j + L) :=
  errInProof_3 adjoinRange.2 logCondition_20

end Arithmetic.TowerBounds
