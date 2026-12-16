import P.ArithmeticMiyaokaYau.NodalCharts.ForCurves
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Chart3
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Forward
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.IsReduced

namespace Arithmetic.Parshin.SchemeSetting

open fibreProper in
theorem fibreProper (k : SchemeBranchSmoothCurveIntegralData) (hN : NodeIdentities) (fibreInProof_2 : SchemeSpecCondition_3) : FibreIdentities := fun E A _ _ _ _ _ _ C 𝒳 f i =>
  ⟨fun h => ⟨h.fibre, h.proper, h.flat, forward hN E A C 𝒳 f i h⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, isReducedInProof f h4, valuationConditionIff k h1 h4⟩⟩

end Arithmetic.Parshin.SchemeSetting
