import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Asymptotic Fermat over number fields of bounded degree, with an explicit exponent bound: for every
`d`, every `n ≥ C(d)` and every number field of degree `≤ d`, `xⁿ + yⁿ = 1` implies `xy = 0` or both
`x` and `y` are roots of unity, where
`C = fermatExponentBound lamIdentity_11 arithmeticExplicitInequalities_9 (rangeInProof_21 corollariesInProof_41)`.
Proved in the source as `Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.asymptoticFermat` (project 05). -/

namespace AsymptoticFermat

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def lamIdentity_11 (d n : ℕ) : ℕ := tower 2 (2500 * 2 ^ d * (n + 2))

def arithmeticExplicitInequalities_9 (d : ℕ) : ℕ := 2 * d ^ 2 * (d ^ 4 + d ^ 2 + d) + d ^ 2

def corollariesInProof_41 (d J : ℕ) : ℕ := 3 ^ J * (d * (2 ^ (d + 1) * 9 ^ (d * J) + 1) ^ (d + 1))

section

open NumberField Module Height

def AsymptoticFermatBound (N : ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, N d ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def rangeInProof_21 (B : ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1)

def rangeInProof_50 (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ e ∈ Finset.range (d + 1), (A e 0 + C e)

def rangeInProof_57 (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  2 * (5 + rangeInProof_50 A C d + rangeInProof_50 A C d * rangeInProof_50 A C d * d)

def fermatExponentBound (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ) (d : ℕ) : ℕ :=
  rangeInProof_57 A C d * g d + rangeInProof_57 A C d + 1

end

def Statement : Prop :=
  AsymptoticFermatBound (fermatExponentBound lamIdentity_11 arithmeticExplicitInequalities_9
    (rangeInProof_21 corollariesInProof_41))

end AsymptoticFermat
