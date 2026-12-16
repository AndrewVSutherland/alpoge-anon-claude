module

public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.IntegrableOnGtRexp2

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology
open ZeroFreeHalfPlane.BddMulAEStronglyMeasurableTheory

theorem analyticOnNhdGtIoi {f : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => f t * Complex.exp (-(σ : ℂ) * t)) (Set.Ioi 0)) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-s * t))
      {s : ℂ | σ₀ < s.re} :=
  (differentiableOnStrictBound hint).analyticOnNhd (isOpenStrictBound σ₀)

end ZeroFreeHalfPlane
