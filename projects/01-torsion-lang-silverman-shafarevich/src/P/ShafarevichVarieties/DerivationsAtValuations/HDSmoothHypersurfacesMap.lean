import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.IsHomogeneousCValuationLeIff

set_option autoImplicit false
noncomputable section

namespace ProjectiveVarieties

theorem hDSmoothHypersurfacesMap : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → SubmonoidMatrixSubmoduleIdealData := by
  intro o u k L _ _ _ _ hfg σ _ _ z D hD M s hM
  obtain ⟨L', _, _, _, _, ω, hf, hω⟩ := RootsMapLeOfMaxLeRightTheory.pNeNatDegree k L M s hM
  choose D' hD' using fun i => ((o.smoothHypersurfaces k L').2.2 L).1 (D i)
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, D', ω, hf, hω, hD', fun h hh O hO => ?_⟩
  obtain ⟨v, hvImpl, hle⟩ := u.coeffMembership k L hfg σ z D hD M hM _ hh (O.comap (algebraMap L L')) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  refine ⟨fun i => algebraMap L L' (v i), hvImpl, ?_⟩
  have h1 : (Matrix.of fun a b => D' a (algebraMap L L' (v b))).det = algebraMap L L' (UniformBoundedness.ReductionModP.J.evalInProof D v) := by
    rw [UniformBoundedness.ReductionModP.J.evalInProof, RingHom.map_det]
    congr 1
    ext a b
    exact hD' a (v b)
  rw [h1]
  exact RootsMapLeOfMaxLeRightTheory.up (algebraMap L L') O hM (by rw [mul_pow, hω, map_mul, map_pow]) hle

end ProjectiveVarieties
