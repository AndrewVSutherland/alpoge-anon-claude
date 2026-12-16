import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.ExtendDefCastLEInjective

set_option autoImplicit false
namespace UniformPoints.ToRatAlgebraDivisionRingTheory
theorem grw (wd : SmoothHypersurfaces.EffectiveFormImpl.MvPolynomialTotalDegreeCondition_9) (sz : SmoothHypersurfaces.EffectiveFormImpl.SizedImpl) : UniformPoints.ValAlgCondition := by
  intro L _ _ ι _ y t
  exact ⟨fun _ _ _ s _ _ l e => ⟨val wd s.injective l e, isHomogeneousEqEval wd s.injective l e, vanishingIdealIff wd s.injective l e, pNeNatDegree wd s.injective l e⟩, algGt_2 wd sz⟩
end UniformPoints.ToRatAlgebraDivisionRingTheory
