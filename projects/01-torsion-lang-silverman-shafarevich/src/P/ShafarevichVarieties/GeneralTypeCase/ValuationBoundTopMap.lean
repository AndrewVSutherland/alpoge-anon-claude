import P.ShafarevichVarieties.GeneralTypeCase.ArithmeticPointsLogHeightData
import P.ShafarevichVarieties.GeneralTypeCase.ValuationPosIff

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.GeneralTypeCase

namespace ProjectiveVarieties.G

open Vleft in
theorem valuationBoundTopMap : EffectiveChartAtData → ValuationSubringOverCondition_2 := by
  intro _ N K R _ _ _ x O x0 o
  obtain ⟨l₀, n0, valuationBound⟩ := top O x0
  obtain ⟨B, h, d, k⟩ := ring (K := K) o n0 valuationBound
  refine ⟨B, Set.ext fun a => (h a).trans ⟨?_, ?_⟩, d, ⟨l₀, n0, fun j => (natDegreeBound n0).2 (valuationBound j)⟩, fun l n =>
    ⟨fun q => (k l (subIff_2 valuationBound n q)).1, fun B' d' q => (k l (subIff_2 valuationBound n fun j => (d' _ (q j)).1)).2 B' (fun a m => (d' a m).2) q⟩⟩
  · rintro ⟨f, g, m, a, b, e, r⟩
    exact ⟨f, g, m, l₀, a, b, n0, fun j => (natDegreeBound n0).2 (valuationBound j), (valuationIff (pow_ne_zero _ n0)).2 e, r⟩
  · rintro ⟨f, g, m, l, a, b, n, q, e, r⟩
    exact ⟨f, g, m, a, b, ((valuationIff (pow_ne_zero _ n)).1 e).trans (by rw [map_pow, map_pow, subIff_2 valuationBound n q]), r⟩

end ProjectiveVarieties.G
