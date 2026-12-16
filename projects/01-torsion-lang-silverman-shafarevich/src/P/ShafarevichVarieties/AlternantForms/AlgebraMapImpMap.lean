import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.FlatIntegralModels.TrdegFrobeniusDef

namespace ProjectiveVarieties

theorem algebraMapImpMap : SmoothHypersurfacesSatGenFlowData → PerfectFieldIdealCondition := by
  intro _ N n k E _ _ _ _ P x D p h hx li f hf
  exact ArithmeticActionSpanBoundCondition.rangeEqIdeal P x D (fun K _ _ y a b => (h K (algebraMap k K) y ⟨a, b⟩).imp fun w q v m => q.2.ge m) hx li f hf

end ProjectiveVarieties
