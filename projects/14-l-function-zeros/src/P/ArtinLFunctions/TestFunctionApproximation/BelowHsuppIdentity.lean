module

public import P.ArtinLFunctions.TestFunctionApproximation.RangeTarget

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem belowHsuppIdentity {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (η : ℝ)
    (φ : G → ℕ → ℕ → ℕ → ℝ) (lab : ι → G) (num start : ι → ℕ) :
    belowHsupp η φ (fun k => lab (e k)) (fun k => num (e k)) (fun k => start (e k)) =
      belowHsupp η φ lab num start := by
  classical
  funext τ u
  unfold belowHsupp
  rw [Finset.sum_filter, Finset.sum_filter]
  convert Equiv.sum_comp e (fun i => if lab i = τ then
    polyInProof η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0) using 1

end ArtinLSeries.IntervalIntegralEVariationOnTheory
