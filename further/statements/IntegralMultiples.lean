import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Integral points among the multiples of a point, with one explicit bound
`N = integralMultipleIndexBound (integerConstant 49) (rangeInProof_25 lamIdentity_11)`: for every curve
`y² = x³ + Ax + B` with `A, B ∈ ℤ`, `4A³ + 27B² ≠ 0` and `IsScalingMinimal A B`, and every non-torsion rational
point `P`, each `n ∈ ℤ` such that `x(nP) ∈ ℤ` has `|n| ≤ N`; `N` depends neither on the curve nor on `P`.
Proved in the source as `Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.integralMultiples_natAbs_le`
(project 05). -/

namespace IntegralMultiples

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)

def lamIdentity_11 (d n : ℕ) : ℕ := tower 2 (2500 * 2 ^ d * (n + 2))

section

open IsDedekindDomain NumberField Real Module

def IsScalingMinimal (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ x ∧ (p : ℤ) ^ 6 ∣ y)

end

section

open Real Filter Topology WeierstrassCurve

def shortWeierstrass (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

def negCubicDiscr (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

abbrev ShortWeierstrassPoint (A B : ℤ) : Type := (shortWeierstrass A B).toAffine.Point

def IsIntegralPoint {A B : ℤ} : ShortWeierstrassPoint A B → Prop
  | .zero => False
  | .some x _ _ => ∃ n : ℤ, x = n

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

def stepInProof_11 (c : ℕ → ℕ) (d : ℕ) : ℕ :=
  let step : (ℕ → ℕ) → ℕ → ℕ := fun b n => (b n + b (2 * n)) * (3 + 16 * n * (n + 1))
  37 * step (step (step c)) d + 1

def primrecInProof_25 (c : ℕ → ℕ) (d : ℕ) : ℕ := 28 * c d + 20

def primrecInProof_24 (c : ℕ) : ℕ := 6 * c

def rangeInProof_70 (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), c j) *
    (10 + 5 * (k * (k * (k + 2 * d * k * k * (d * k + 2)) +
        2 * (d * k) * k * k * (d * k * k + 2)) +
      2 * (d * k * k) * k * k * (d * k * k * k + 2)) +
      4 * (6 * k * k + 3 * k + 12))

def computableInProof_16 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := A d 0 + 5

def rangeInProof_44 (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  rangeInProof_70 (stepInProof_11 (primrecInProof_25 (computableInProof_16 A))) d k

def rangeInProof_25 (A : ℕ → ℕ → ℕ) : ℕ := primrecInProof_24 (rangeInProof_44 A 1 3)

section

open Real Polynomial

def IntegralMultipleBound (N : ℕ) : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → ∀ P : ShortWeierstrassPoint A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, IsIntegralPoint (n • P) → n.natAbs ≤ N

def integralMultipleIndexBound (K c : ℕ) : ℕ := (c + corollariesInProof_13) * maxRangeFactorial K

end

def Statement : Prop :=
  IntegralMultipleBound (integralMultipleIndexBound (integerConstant 49) (rangeInProof_25 lamIdentity_11))

end IntegralMultiples
