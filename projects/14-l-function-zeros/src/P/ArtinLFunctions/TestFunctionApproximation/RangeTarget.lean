module

public import P.ResidueBoxFamilies.GaloisShiftParameters.PowerSeriesCondition
public import P.ArtinLFunctions.ExplicitFormula.Target

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def rangeFilter_9 (η β a Δ : ℝ) : Finset ℕ :=
  (Finset.range (⌈(a + Δ) / η⌉₊ + 1)).filter fun s => a ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ a + Δ

noncomputable def expRangeFilter (η β a Δ : ℝ) (ψ : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-(u / 2)) * ∑ s ∈ rangeFilter_9 η β a Δ, Real.exp ((s : ℝ) * η / 2) * polyInProof η ψ s u

noncomputable def rangeInProof_16 (η β : ℝ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), ψ k

open scoped Classical in
noncomputable def labPoly {κ : Type*} [Fintype κ] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (lab : κ → G) (num : κ → ℕ) (S : κ → Finset ℕ) (w : κ → ℕ → ℝ) : G → ℝ → ℝ :=
  fun τ u => ∑ i with lab i = τ, ∑ s ∈ S i,
    w i s * polyInProof η (φ τ ⌊(s : ℝ) * η⌋₊ (num i)) s u

open scoped Classical in
noncomputable def polyInProof_14 (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (mvPowerSeriesConstantCoeff_5 : G) (n s : ℕ) :
    G → ℝ → ℝ :=
  fun τ u => if mvPowerSeriesConstantCoeff_5 = τ then polyInProof η (φ τ ⌊(s : ℝ) * η⌋₊ n) s u else 0

noncomputable def rangeTarget (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range R, if (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ then
    (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ else 0

end ArtinLSeries.IntervalIntegralEVariationOnTheory
