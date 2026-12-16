import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.TorusIntegralIdentity
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.AnalyticOnNhdBall
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ENNRealLeBall
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.StrictMonoGtAtTop

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic.Hyperbolic

open StepProofs.SpaceIsOpenCondition in
private theorem analyticOnNhdInProof_4 {n : ℕ} {Ω : Set (Space n)} (mvPowerSeriesPderiv : IsOpen Ω)
    {f : Space n → ℂ} (hf : DifferentiableOn ℂ f Ω) : AnalyticOnNhd ℂ f Ω := by
  intro y hy
  obtain ⟨R, hR, hAevalAevalIdentity_2⟩ := nhds_basis_closedBall.mem_iff.1 (mvPowerSeriesPderiv.mem_nhds hy)
  have hd := hf.mono hAevalAevalIdentity_2
  exact MkContinuousApplyIsUnitIffForallNeTheory.analyticOnNhdBall_3 hR hd.continuousOn
    (fun z hz => TorusIntegrableTorusIntegralConstTheory.torusIntegralIdentity hR hd hz) y (mem_ball_self hR)

open StepProofs.SpaceIsOpenCondition in
theorem monoInProof_9 : SpaceIsOpenCondition := by
  intro n Ω mvPowerSeriesPderiv
  refine ⟨fun h hh => ⟨analyticOnNhdInProof_4 mvPowerSeriesPderiv hh, fun y s hs hsub =>
    CircleMapMemClosedBallInsertNthTheory.eNNRealLeBall_3 hs (hh.mono hsub)⟩,
    fun h hb => MeasurableSpaceTopologicalSpace.strictMonoGtAtTop_2 mvPowerSeriesPderiv h hb⟩

end Arithmetic.Hyperbolic
