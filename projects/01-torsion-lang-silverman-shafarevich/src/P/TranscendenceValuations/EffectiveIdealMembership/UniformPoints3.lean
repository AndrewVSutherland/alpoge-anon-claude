import P.TranscendenceValuations.EffectiveIdealMembership.UniformCmpCondition
import P.TranscendenceValuations.EffectiveIdealMembership.MapEvalMapRename

set_option autoImplicit false
theorem UniformPoints.MonLinTheory.uniformPoints_124 : UniformPoints.ComputableUniformlyCondition_2 := fun ⟨c, hc, H⟩ => ⟨c, hc, fun σ _ _ _ _ ι κ _ _ _ π q w l =>
  UniformPoints.MonLinTheory.sMemEval π (fun α q w => H σ ι κ α π q w l) q w⟩
