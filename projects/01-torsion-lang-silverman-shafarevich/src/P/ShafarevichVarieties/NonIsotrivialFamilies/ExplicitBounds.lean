import P.ShafarevichVarieties.HypersurfaceFiniteness.ExplicitBounds
import P.ArithmeticHyperbolicity.LogGeneralType.LangVojtaGenerated
import P.ArithmeticHyperbolicity.PluriformHeightBounds.Arithmetic

namespace SmoothHypersurfaces

open Arithmetic Arithmetic.Hyperbolic

theorem explicitBounds_15 : ExplicitBoundsImpl :=
  have i := Log.existsLift
  have s := Log.filterInProof_2
  have t := BombieriLang.filterInProof_2
  ⟨t.compactness, t.compactnessInProof t.localFrameInProof_3 t.localFrameInProof_2, t.evaluation, BombieriLang.integralFilter_2,
    s.logInProof_20 i.resolution i.principal i.birationalInProof_18 (s.familiesInProof_2 i.birationalInProof_17), i.openPartialHomeomorphEqTarget,
    i.birationalInProof, i.birationalInProof_2, i.birationalInProof_7, i.birationalInProof_4, i.birationalInProof_10, i.birationalInProof_9,
    i.birationalInProof_11, i.birationalInProof_12, i.equivFinIsIntegral, BombieriLang.arithmeticInProof_100⟩

end SmoothHypersurfaces
