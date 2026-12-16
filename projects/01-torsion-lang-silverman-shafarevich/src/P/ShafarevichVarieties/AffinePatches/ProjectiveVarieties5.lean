import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.DifferentialMapCoeffs

set_option autoImplicit false

theorem ProjectiveVarieties.projectiveVarieties_28 : ProjectiveVarieties.CramerGeneratesSolutionsGlobalData → ProjectiveVarieties.UniformBoundsValuationIffUniformData → ProjectiveVarieties.IsDomainIsNoetherianRingCondition → ProjectiveVarieties.IntegralClosureCondition → ProjectiveVarieties.DerivationIsIntegralCondition → ProjectiveVarieties.OpensDifferentiableAtToMulData := by
  intro _ _ ha fn starIdentity_2 k L _ _ _ _ B _ fg σ _ _ D m g hD hg
  refine ProjectiveVarieties.IsFractionalOfFgMapCoeffsCTheory.differentiableAtGtTop B fg (fn k L B fg) g fun _ _ _ => ha (integralClosure B L) L g fun O natDegreeBound h => ?_
  obtain ⟨u, h1, h2⟩ := hg O ⟨natDegreeBound, (ProjectiveVarieties.IsFractionalOfFgMapCoeffsCTheory.detLog B 0 (fun _ _ => isIntegral_zero) O h).1⟩
  have j : UniformBoundedness.ReductionModP.J.evalInProof D u ∈ O := by
    rw [UniformBoundedness.ReductionModP.J.evalInProof, Matrix.det_apply']
    exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ =>
      (ProjectiveVarieties.IsFractionalOfFgMapCoeffsCTheory.detLog B (D (τ i)) (starIdentity_2 k L B fg _ (hD _)) O h).2 _ (h1 i))
  rw [one_mul] at h2
  exact (O.valuation_le_one_iff g).1 (h2.trans (pow_le_one' ((O.valuation_le_one_iff _).2 j) m))
