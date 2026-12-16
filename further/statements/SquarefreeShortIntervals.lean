import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Squarefree numbers in short intervals, asymptotically, with an explicit threshold. For all natural numbers
`a`, `b`, `N`, `L` with `N ≥ N₀(a, b)`, `N ≤ L ^ (a + 1)` and `L ≤ N`, the number of squarefree `m ∈ (N, N + L]`
differs from `(6 / π ^ 2) L` by at most `L / (b + 1)`; here `N₀ = squarefreeShortIntervalThreshold
arithmeticInProof_131` is an explicit tower-type bound.
Proved in the source as `Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.squarefree_shortIntervals` (project 05). -/

noncomputable section

namespace SquarefreeShortIntervals

open Finset Real

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def abcStatementTower_4 (q t : ℕ) : ℕ := tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

def arithmeticExplicitInequalities_5 (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

def explicitInequalities_11 : ℕ → ℕ → ℕ := arithmeticExplicitInequalities_5 abcStatementTower_4

def arithmeticInProof_131 (e H n : ℕ) : ℕ := (H + 2) ^ explicitInequalities_11 e n

def corollariesUpdateCondition_3 (d H : ℕ) : ℕ := ((2 * d + 1) * ((d + 1) * H)) ^ (2 * d + 1)

def corollariesUpdateCondition_17 (d H b : ℕ) : ℕ := corollariesUpdateCondition_3 d H + 18 * (d + 1) * (b + 1)

def corollariesUpdateCondition_8 (H : ℕ) : ℕ := 2 * H + 3

def corollariesUpdateCondition_34 (a : ℕ) : ℕ := 4 * (a + 1)

def corollariesUpdateCondition_30 (a b : ℕ) : ℕ := 12 * (corollariesUpdateCondition_34 a + 1) * (b + 1)

def corollariesUpdateCondition_12 (d H J l : ℕ) : ℕ := ((d + 1) * H * (J * l + 1) ^ d) ^ J

def corollariesUpdateCondition_18 (K : ℕ → ℕ → ℕ → ℕ) (d H J : ℕ) : ℕ :=
  corollariesUpdateCondition_12 d H J (corollariesUpdateCondition_8 H) * 2 ^ (J * d) *
      K (J * d) (corollariesUpdateCondition_12 d H J (corollariesUpdateCondition_8 H)) 0 +
    corollariesUpdateCondition_12 d H J (corollariesUpdateCondition_8 H)

def corollariesUpdateCondition_32 (d H a b : ℕ) : ℕ :=
  12 * (b + 1) * (corollariesUpdateCondition_34 a * corollariesUpdateCondition_8 H + d * corollariesUpdateCondition_30 a b) + corollariesUpdateCondition_17 d H b

def corollariesUpdateCondition_7 (K : ℕ → ℕ → ℕ → ℕ) (d H a b : ℕ) : ℕ :=
  corollariesUpdateCondition_32 d H a b ^ (a + 1) + corollariesUpdateCondition_30 a b * corollariesUpdateCondition_8 H +
    9 * corollariesUpdateCondition_18 K d H (corollariesUpdateCondition_30 a b) * corollariesUpdateCondition_17 d H b ^ (4 * a + 5) + 1

def powerFreeShortIntervalThreshold (K : ℕ → ℕ → ℕ → ℕ) (d H k a b : ℕ) : ℕ :=
  corollariesUpdateCondition_7 K d H a b + (3 * (b + 1) * 4 ^ (k * corollariesUpdateCondition_17 d H b)) ^ (a + 1)

def squarefreeShortIntervalThreshold (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  powerFreeShortIntervalThreshold K 1 1 2 a b

open scoped Classical in
def SquarefreeShortIntervalBound (N₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b N L : ℕ, N₀ a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
    |(#{m ∈ Ioc N (N + L) | Squarefree m} : ℝ) - 6 / π ^ 2 * (L : ℝ)| ≤
      (L : ℝ) / ((b : ℝ) + 1)

def Statement : Prop := SquarefreeShortIntervalBound (squarefreeShortIntervalThreshold arithmeticInProof_131)

end SquarefreeShortIntervals
