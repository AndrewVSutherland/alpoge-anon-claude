import P.ShafarevichVarieties.HypersurfaceFiniteness.ExplicitBounds
import P.ShafarevichVarieties.HypersurfaceFiniteness.ValuationConditionIff

set_option autoImplicit false
namespace SmoothHypersurfaces
open MvPolynomial

theorem charZeroAlgebraMapMap : MvPolynomialIsHomogeneousCondition_6 → CoeffEvalCondition → MvPolynomialIdealCondition_3 := by
  intro fb coeffIffRange n d N s e k K _ _ _ _ x g F hd hx _ hF hs hm
  have : CharZero k := (algebraMap k ℂ).charZero
  have key := hMap_59.oneLeValuation_5 e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb n d k K F _ hd hF hs (hMap_59.toFiniteImage_2 e x fun l => aeval x (g l))
    fun T hT O hO hTO => hm O hO ((key O).1 ⟨T, hT, hTO⟩)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Or.inl ⟨h, fun α => hMap_59.isAlgebraicInProof_17 _ _ (h3 α)⟩
  refine Or.inr ⟨p, m, τ, fun i => f * ackMembership τ i, hp, (coeffIffRange k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, h6Impl⟩ := h4 O hO
  obtain ⟨t, c, z, h7, h8Impl, h9Impl⟩ := (coeffIffRange k K p m τ (f * ackMembership τ i)).2 O _ ρ hO h5 (h6Impl i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(h8Impl a e i).1, fun hb => (h8Impl a e i).2 ((key O).2 hb)⟩, h9Impl⟩

end SmoothHypersurfaces
