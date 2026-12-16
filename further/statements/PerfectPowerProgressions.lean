import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Perfect powers in arithmetic progressions, with one explicit bound: if `n, d > 0` are coprime,
`l ≥ 2`, `n (n + d) ⋯ (n + (k - 1) d) = y ^ l` in `ℕ`, and `k ≥ 5` or (`k = 4` and `l ≥ 3`), then
`n, d, k, y, l` are all at most `powerProgressionBound arithmeticInProof_271`.
The hypotheses are explicit arguments of the internal theorem, so `Statement` quantifies over them.
Proved in the source as `Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.perfectPowerProgression_bounded`
(project 05). -/

namespace PerfectPowerProgressions

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def abcStatementTower_4 (q t : ℕ) : ℕ := tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

def arithmeticExplicitInequalities_5 (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

def explicitInequalities_11 : ℕ → ℕ → ℕ := arithmeticExplicitInequalities_5 abcStatementTower_4

def arithmeticInProof_131 (e H n : ℕ) : ℕ := (H + 2) ^ explicitInequalities_11 e n

def arithmeticInProof_271 (e H n : ℕ) : ℕ := arithmeticInProof_131 e H n + 1

def progressionProduct (n d k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i * d)

def IsPerfectPowerProgression (n d k y l : ℕ) : Prop :=
  0 < n ∧ 0 < d ∧ n.Coprime d ∧ 2 ≤ l ∧ progressionProduct n d k = y ^ l

def corollariesInProof_215 (b : ℕ) : ℕ := (1071 * b) ^ 8 + 1

def maxInProof_64 : ℕ := max (max (corollariesInProof_215 3) (corollariesInProof_215 2)) (max (corollariesInProof_215 4) 3)

def corollariesInProof_323 (k c : ℕ) : ℕ := (k ^ k * c) ^ 4

def maxInProof_63 (c : ℕ) : ℕ := max (2 ^ 100) (2 ^ 55 * c ^ 2 + 1)

def maxInProof_75 (c : ℕ) : ℕ := max (maxInProof_63 c) (max maxInProof_64 64)

def maxRange_9 (c : ℕ) (g : ℕ → ℕ) : ℕ :=
  (maxInProof_75 c * ∑ k ∈ Finset.range (maxInProof_75 c), corollariesInProof_323 k (g k)) ^ maxInProof_75 c +
    maxInProof_75 c + ∑ k ∈ Finset.range (maxInProof_75 c), corollariesInProof_323 k (g k)

def powerProgressionBound (K : ℕ → ℕ → ℕ → ℕ) : ℕ := maxRange_9 (K 30 (600 ^ 30) 1) (fun k => K k (k ^ k) 3)

def Statement : Prop :=
  ∀ n d k y l : ℕ, IsPerfectPowerProgression n d k y l → (5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) →
    n ≤ powerProgressionBound arithmeticInProof_271 ∧ d ≤ powerProgressionBound arithmeticInProof_271 ∧
      k ≤ powerProgressionBound arithmeticInProof_271 ∧ y ≤ powerProgressionBound arithmeticInProof_271 ∧
        l ≤ powerProgressionBound arithmeticInProof_271

end PerfectPowerProgressions
