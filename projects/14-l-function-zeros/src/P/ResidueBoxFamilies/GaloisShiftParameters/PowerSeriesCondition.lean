module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace ArtinLSeries

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def polyInProof (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (u : ℝ) : ℝ :=
  if (s : ℝ) * η ≤ u then ψ ⌊(u - s * η) / η⌋₊ else 0

open scoped Classical in
noncomputable def belowHsupp {ι : Type*} [Fintype ι] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (lab : ι → G) (num start : ι → ℕ) : G → ℝ → ℝ :=
  fun τ u => ∑ i with lab i = τ,
    polyInProof η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u

noncomputable def iicRexp (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊rexp T⌋₊ with p.Prime ∧ K0 < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * f (c ^ j * τ) u * rexp (-u)

noncomputable def rexpInProof (T : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, f τ u * rexp (-u)

noncomputable def eNNRealLeMetric (T : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, f τ u

def PowerSeriesCondition (sh : G → ℕ → ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → β ≤ 1 / 10 → ∃ c1 : ℝ, 0 < c1 ∧ ∃ C1 : ℝ, ∃ K0 : ℕ,
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ δ : ℝ, 0 < δ → ∀ powerSeries : ℝ, ∃ T ≥ powerSeries, ∃ η : ℝ, 0 < η ∧ η ≤ β ∧
      ∃ φ : G → ℕ → ℕ → ℕ → ℝ,
        (∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n) ∧
        (∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0) ∧
        (∀ (τ : G) (b n : ℕ), rexp (ε * T) ≤ n → (n : ℝ) ≤ rexp (9 / 10 * T) →
          c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k) ∧
        ∀ (ι : Type) [Fintype ι] (lab : ι → G) (num start : ι → ℕ),
          (∀ i, rexp (ε * T) ≤ num i ∧ (num i : ℝ) ≤ rexp (9 / 10 * T)) →
          (∀ i, (start i : ℝ) * η + β ≤ T) →
          (∀ i j, i ≠ j → lab i = lab j →
            (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
          iicRexp sh K0 T (belowHsupp η φ lab num start) ≤
            rexpInProof T (belowHsupp η φ lab num start) * eNNRealLeMetric T (belowHsupp η φ lab num start) /
                Fintype.card G +
              ∑ i, (num i : ℝ) ^ 2 * rexp (-((start i : ℝ) * η)) *
                (C1 * Real.log (num i) + δ * T) +
              rexp (ε * T) * (1 + rexpInProof T (belowHsupp η φ lab num start))

end ArtinLSeries
