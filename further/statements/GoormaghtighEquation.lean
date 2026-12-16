import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Goormaghtigh's equation, effectively: there is one explicit
`T = goormaghtighMax integerConstant (factorialRange_6 arithmeticInProof_131)` such that every solution of
`(x^m - 1)/(x - 1) = (y^n - 1)/(y - 1)` in naturals with `2 ≤ x < y` and `3 ≤ n < m` (stated as
`∑_{i<m} x^i = ∑_{i<n} y^i`) has `x, y, m, n ≤ T`. This is effective finiteness, not a classification of
the solutions.
Proved in the source as `Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.goormaghtigh_bounded` (project 05). -/

namespace GoormaghtighEquation

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)

def abcStatementTower_4 (q t : ℕ) : ℕ := tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

def arithmeticExplicitInequalities_5 (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

def explicitInequalities_11 : ℕ → ℕ → ℕ := arithmeticExplicitInequalities_5 abcStatementTower_4

def arithmeticInProof_131 (e H n : ℕ) : ℕ := (H + 2) ^ explicitInequalities_11 e n

noncomputable section

open Polynomial

def factorialInProof_39 (e H : ℕ) : ℕ := (2 * e).factorial * (H + 1) ^ (2 * e + 1)

def factorialRange_6 (K : ℕ → ℕ → ℕ → ℕ) (e H : ℕ) : ℕ :=
  ((e + 1) * (2 ^ e * (e + 1) * H)) ^ 2 * factorialInProof_39 e (2 ^ e * (e + 1) * H) ^ 4 *
    (∑ a ∈ Finset.range (e + 1), K a (2 ^ e * (e + 1) * H) 3) ^ 4

def IsGoormaghtighSolution (x y m n : ℕ) : Prop :=
  2 ≤ x ∧ x < y ∧ 3 ≤ n ∧ n < m ∧ ∑ i ∈ Finset.range m, x ^ i = ∑ i ∈ Finset.range n, y ^ i

def corollariesInProof_419 (P : ℕ) : ℕ :=
  (2 ^ 22 * (P + 1) ^ (85 + P)) ^ (85 + P) + 2 ^ 22 * (P + 1) ^ (85 + P) + (85 + P)

def corollariesInProof_459 (M : ℕ) : ℕ :=
  4 * (M ^ 2 * 1024 ^ 21) ^ (M ^ 2 * 1024 ^ 21 + 105) + (M ^ 2 * 1024 ^ 21 + 105)

def maxInProof_66 (K : ℕ → ℕ) : ℕ :=
  max (corollariesInProof_419 ((K 19 ^ 20 + 1) * 2 ^ 42)) (corollariesInProof_459 (K 19 ^ 20 + 1))

def GoormaghtighBound (T : ℕ) : Prop :=
  ∀ x y m n : ℕ, IsGoormaghtighSolution x y m n → x ≤ T ∧ y ≤ T ∧ m ≤ T ∧ n ≤ T

def goormaghtighMax (K : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : ℕ :=
  max (maxInProof_66 K) (1 + B 3 4 + B 3 4 ^ 2 + B 3 4 ^ 3 + 5)

end

def Statement : Prop :=
  GoormaghtighBound (goormaghtighMax integerConstant (factorialRange_6 arithmeticInProof_131))

end GoormaghtighEquation
