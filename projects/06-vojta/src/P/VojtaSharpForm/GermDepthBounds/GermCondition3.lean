module
public import P.VojtaSharpForm.GermDepthBounds.GermCondition2

namespace Arithmetic.V.SharpForm

public theorem germCondition_3 : GermCondition_11 := by
  intro hS hZImpl hP F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl h11Impl h12
  have hs : 𝒢.LogCardCondition_6 a a' X L r ξ y I v u := ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl, h11Impl, h12⟩
  obtain ⟨N, τ, hb, hu, hl, hsatImpl⟩ := hS F 𝒢 a a' X L r ι γ β ξ y I v u hs
  refine ⟨N, τ, hb, hu, hl, fun w C => ?_⟩
  have hz := hZImpl F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl hsatImpl w C
  have hp := hP F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl hsatImpl w C
  exact ⟨hz.1, fun q hq hn hw hwq => ⟨hz.2 q hq hn hw hwq, hp q hq hn hw hwq⟩⟩

end Arithmetic.V.SharpForm
