import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Primitive divisors in elliptic divisibility sequences, with one explicit threshold
`N = primitiveDivisorThreshold (integerConstant 49) (explicitInequalities_11 3 15)`: for every curve
`y² = x³ + Ax + B` with `A, B ∈ ℤ`, `4A³ + 27B² ≠ 0` and `IsScalingMinimal A B` (required at every prime,
2 and 3 included), every non-torsion rational point `P` and every `n ≥ N`, some prime divides the denominator
of `x(nP)` but not the denominator of `x(mP)` for any `0 < m < n`.
Proved in the source as `Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.exists_ellipticPrimitiveDivisor`
(project 05). -/

namespace EllipticPrimitiveDivisors

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)

def abcStatementTower_4 (q t : ℕ) : ℕ := tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

def arithmeticExplicitInequalities_5 (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

def explicitInequalities_11 : ℕ → ℕ → ℕ := arithmeticExplicitInequalities_5 abcStatementTower_4

section

open IsDedekindDomain NumberField Real Module

def IsScalingMinimal (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ x ∧ (p : ℤ) ^ 6 ∣ y)

end

section

open Real Filter Topology WeierstrassCurve

def shortWeierstrass (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

def negCubicDiscr (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

abbrev ShortWeierstrassPoint (A B : ℤ) : Type := (shortWeierstrass A B).toAffine.Point

end

section

open Real Polynomial

def xDen {A B : ℤ} : ShortWeierstrassPoint A B → ℕ
  | .zero => 0
  | .some x _ _ => x.den

end

section

open Real

def corollariesInProof_51 : ℕ := 15

def corollariesInProof_13 : ℕ := 8

def corollariesInProof_57 : ℕ := 26 + 3 * corollariesInProof_51

def corollariesInProof_63 (K : ℕ) : ℕ := 7 * K + 160

def corollariesInProof_283 : ℕ := 41 + 160 * corollariesInProof_57

def corollariesInProof_122 : ℕ := 4 ^ corollariesInProof_283 * (4 ^ corollariesInProof_283 - 1) / 2

def rangeFactorial_15 : ℕ :=
  ∑ i ∈ Finset.range (4 ^ (corollariesInProof_283 + 1)), ((i + 1) * (58).factorial) ^ 2

def rangeFactorial_9 : ℕ := 2 * (4 ^ (corollariesInProof_283 + 1) - 1) * rangeFactorial_15

def corollariesInProof_61 (K : ℕ) : ℕ := 2 * corollariesInProof_122 * corollariesInProof_63 K

def corollariesInProof_49 (H : ℕ) : ℕ := 7 * 9 ^ H

def corollariesInProof_121 (K : ℕ) : ℕ :=
  (corollariesInProof_49 (1 + corollariesInProof_13 * corollariesInProof_61 K) + 1) ^ 2 * (corollariesInProof_61 K + 1)

def maxRangeFactorial (K : ℕ) : ℕ := max rangeFactorial_9 (corollariesInProof_121 K)

end

section

open Real Polynomial

def EllipticPrimitiveDivisorBound (N : ℕ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → ∀ P : ShortWeierstrassPoint A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ xDen (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ xDen (m • P)

def primitiveDivisorThreshold (K E : ℕ) : ℕ := 2 * (8 * maxRangeFactorial K * (2 * E + 20) + 1) + 1

end

def Statement : Prop :=
  EllipticPrimitiveDivisorBound (primitiveDivisorThreshold (integerConstant 49) (explicitInequalities_11 3 15))

end EllipticPrimitiveDivisors
