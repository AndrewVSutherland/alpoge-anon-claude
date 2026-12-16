import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Asymptotic Fermat with coefficients over number fields of bounded degree, with an explicit bound
`C = fermatExponentBound lamIdentity_11 arithmeticExplicitInequalities_9 (rangeInProof_21 corollariesInProof_41)`:
for every number field `F` of degree `≤ d` and all `a, b ∈ F` nonzero, if `n ≥ C(d) (1 + ht a + ht b)` then every
solution of `a xⁿ + b yⁿ = 1` in `F` has `xy = 0` or both `x` and `y` roots of unity (`ht` is the absolute
logarithmic height). Proved in the source as
`Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.asymptoticFermat_coeff` (project 05). -/

namespace AsymptoticFermatCoefficients

section

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def lamIdentity_11 (d n : ℕ) : ℕ := tower 2 (2500 * 2 ^ d * (n + 2))

def arithmeticExplicitInequalities_9 (d : ℕ) : ℕ := 2 * d ^ 2 * (d ^ 4 + d ^ 2 + d) + d ^ 2

def corollariesInProof_41 (d J : ℕ) : ℕ := 3 ^ J * (d * (2 ^ (d + 1) * 9 ^ (d * J) + 1) ^ (d + 1))

section

open NumberField Module Height

def AsymptoticFermatCoeffBound (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C d * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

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
  AsymptoticFermatCoeffBound (fermatExponentBound lamIdentity_11 arithmeticExplicitInequalities_9
    (rangeInProof_21 corollariesInProof_41))

end AsymptoticFermatCoefficients
