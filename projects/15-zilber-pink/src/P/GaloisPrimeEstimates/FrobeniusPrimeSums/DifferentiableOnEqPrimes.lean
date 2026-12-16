module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IntegrableOnStrictBound
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.DifferentiableOnEqPrimes

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology NumberField


theorem differentiableOnEqPrimes {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (hsh : PrimeCondition_3 sh) {𝒬 : Set ℕ} (offInProof : AtTopIccCondition 𝒬) {δ : ℝ} (hδ : 0 < δ) (hLe_2 : δ ≤ 1 / 2)
    (h : WeightedPrimeSumBound sh 𝒬 δ) (c : Γ) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (sh c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card Γ : ℂ) / (w - 1) := by
  obtain ⟨ℓ, hℓ⟩ := integrableOnStrictBound_2 hsh offInProof hδ hLe_2 h c
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast Fintype.card_pos
  obtain ⟨u, hu, hu'⟩ := differentiableOnEqPrimes_2 (hsh.1 c) (hsh.finitePlaceLeOne c) hα hα'
    hδ hℓ
  refine ⟨u, hu, fun w hw => ?_⟩
  rw [hu' w hw]
  push_cast
  rfl

end ZeroFreeHalfPlane
