import Mathlib

namespace PosDefSeparatedTheory

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def valueImpl (P : Matrix κ κ ℝ) (x : κ → ℝ) : ℝ := x ⬝ᵥ P *ᵥ x

def BelowInProof (c : ℝ) (P Q : Matrix κ κ ℝ) : Prop := ∀ x, valueImpl P x ≤ c * valueImpl Q x

structure NatAbsMinCondition (A : σ → Matrix κ κ ℤ) (adj : σ → σ) (t : ℕ) (P : Matrix κ κ ℝ) : Prop where
  posDef : P.PosDef
  separated : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ valueImpl P ((↑) ∘ m)
  adjoint : ∀ a, ((A a).map (↑))ᵀ * P = P * (A (adj a)).map (↑)
  bounded : ∀ a x, valueImpl P ((A a).map (↑) *ᵥ x) ≤ t ^ 2 * valueImpl P x

def SecNilIsNilpotentSecData (ρ : ℕ) (P : Matrix κ κ ℝ) : Prop := ∃ x : Matrix κ κ ℤ, x.det ≠ 0 ∧ ∀ i, valueImpl P ((↑) ∘ x i) ≤ ρ

def adjInProof_2 (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def adjInProof (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end PosDefSeparatedTheory
