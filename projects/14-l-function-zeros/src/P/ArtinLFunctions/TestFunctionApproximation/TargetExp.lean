module

public import P.ArtinLFunctions.TestFunctionApproximation.RangeTarget

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def expInProof_42 (ε T Δ : ℝ) (r : ℕ) : ℕ :=
  ⌈Real.exp (ε * T) * (2 * ε * T / (2 * ε * T + r * Δ)) * Real.exp ((r : ℝ) * Δ / 2) / ε⌉₊

noncomputable def expInProof_43 (φ : G → ℕ → ℕ → ℕ → ℝ) (ε T Δ : ℝ) (τ : G) (r : ℕ) : ℕ → ℝ :=
  φ τ ⌊(r : ℝ) * Δ⌋₊ (expInProof_42 ε T Δ r)

noncomputable def expInProof_64 (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ : ℝ) (τ : G) (r : ℕ) : ℝ → ℝ :=
  expRangeFilter η β ((r : ℝ) * Δ) Δ (expInProof_43 φ ε T Δ τ r)

noncomputable def targetExp (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ γ : ℝ) (ψ : G → ℂ) (τ : G)
    (r : ℕ) : ℝ :=
  (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ (2 * ε * T) T τ u) /
    ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, expInProof_64 φ η β ε T Δ τ r u

noncomputable def rangeTargetExp (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ γ : ℝ) (ψ : G → ℂ) (R : ℕ) :
    G → ℝ → ℝ :=
  fun τ u => ∑ r ∈ Finset.range R, targetExp φ η β ε T Δ γ ψ τ r * expInProof_64 φ η β ε T Δ τ r u

noncomputable def expInProof_60 (ε T Δ c1 : ℝ) : ℝ :=
  Real.exp (ε * T) * c1 / (40 * Δ * ε)

end ArtinLSeries.IntervalIntegralEVariationOnTheory
