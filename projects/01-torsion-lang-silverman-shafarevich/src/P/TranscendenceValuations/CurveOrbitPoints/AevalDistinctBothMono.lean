import P.TranscendenceValuations.CurveOrbitPoints.SMemEval
import P.TranscendenceValuations.CurveOrbitPoints.IsRelPrimePderiv
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.IsRelPrimeEncardCondition
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights ProjectiveDynamics.CurveOrbitUltraproduct
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem aevalDistinctBothMono : AevalConditionCondition_4 := fun hV aevalDistinct_2 => bothMono fun _ _ _ hp hm => sMemEval hV aevalDistinct_2 hp hm

end
end ProjectiveDynamics.IsRelPrimeEncardCondition
