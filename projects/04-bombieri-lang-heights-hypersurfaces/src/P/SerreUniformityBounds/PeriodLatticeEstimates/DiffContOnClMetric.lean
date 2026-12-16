module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionExpConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairIndepTheory

theorem diffContOnClMetric : DifferentiableOnMetricCondition_6 := by
  intro f R B k hR hf hB
  have hclImpl : DiffContOnCl ℂ f (Metric.ball 0 R) :=
    (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hclImpl
    fun z hz => hB z (Metric.sphere_subset_closedBall hz)

end Corollaries.EllipticTranscendence.PeriodPairIndepTheory
