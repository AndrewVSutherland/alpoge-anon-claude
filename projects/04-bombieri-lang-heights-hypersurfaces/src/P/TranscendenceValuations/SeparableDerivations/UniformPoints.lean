import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis

set_option autoImplicit false
namespace UniformBounds.StopLinTheory
theorem uniformPoints_40 : UniformBounds.GeneralPositionLangCondition := by
  intro logHeightBound evalEqFderiv k _ _ _ N δ d
  choose μ hμ using logHeightBound k N
  obtain ⟨B, hB⟩ := evalEqFderiv μ k N δ d
  refine ⟨B, fun t ht K hK X hX => ?_⟩
  obtain ⟨𝒵, a, b, c⟩ := hB t ht K hK X hX
  refine ⟨𝒵, a, b, fun Z hZImpl => ?_⟩
  obtain ⟨i, e, l, isUnitComap, n⟩ := c Z hZImpl
  exact ⟨i, isUnitComap.imp fun T h => ⟨fun A m => (h.1 A m).trans l, h.2⟩, fun e' h => n (hμ e Z isUnitComap e' h)⟩
end UniformBounds.StopLinTheory
