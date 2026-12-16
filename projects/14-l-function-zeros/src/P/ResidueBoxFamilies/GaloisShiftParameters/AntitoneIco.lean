module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.NNReal.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

abbrev MatrixInProof : Type := ℕ → ℤ → ℝ≥0

namespace MatrixInProof

def of_applyInProof (P : MatrixInProof) (h η : ℝ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if 0 < μ then P j (⌈Real.log (μ / h) / η⌉ - 1) else 0

def SubringLamCondition (P : MatrixInProof) (m : ℕ) (k₀ k₁ : ℤ) : Prop :=
  (∀ k, Antitone fun j => P j k) ∧ (∀ j k, P j k ≤ 1) ∧ (∀ j k, m ≤ j → P j k = 0) ∧
    ∀ j k, P j k ≠ 0 → k₀ ≤ k ∧ k < k₁

def wt (P : MatrixInProof) (η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) : ℝ :=
  ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico k₀ k₁,
    (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))

def matrixInProof_42 (f : ℤ → ℕ) : MatrixInProof := fun j k => if j < f k then 1 else 0

open Classical in
def existsLogCard (P : MatrixInProof) (m : ℕ) (θ : ℝ≥0) (k : ℤ) : ℕ :=
  ((Finset.range m).filter fun j => θ < P j k).card

def BoundCondition (P : MatrixInProof) (ν : ℝ) : Prop :=
  ∀ j k, 0 < P (j + 1) k → 1 / ν ≤ (P j k : ℝ) - P (j + 1) k

end MatrixInProof

end ArtinLSeries
