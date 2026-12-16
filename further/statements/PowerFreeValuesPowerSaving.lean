import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Power-free values of polynomials at integers, with a power saving and explicit constants. Let `f ∈ ℤ[X]` be
separable over `ℚ` of degree `r ≥ 1` with all coefficients of absolute value at most `H`, and let `k ≥ 2`. For
every `X ∈ ℕ`, the number of `m ∈ [1, X]` with `f(m)` nonzero and `k`-free differs from `c X` by at most
`C(r, H, k) X ^ (1 - θ / 2)`, where `c = Σ_d μ(d) ρ_f(d ^ k) / d ^ k`, `θ = 1 / (8 r (|A(r)| + 1))`, and
`C = minDiscr_4 T`, `A = arithmeticExplicitInequalities_12 T` with `T = abcStatementTower_4` are explicit.
Proved in the source as `Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.powerFreeValues_powerSaving`
(project 05). -/

noncomputable section

namespace PowerFreeValuesPowerSaving

open Polynomial

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def abcStatementTower_4 (q t : ℕ) : ℕ := tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

def IsPowerFree (k : ℕ) (n : ℤ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ n

open scoped Classical in
def powerFreeCount (f : ℤ[X]) (k X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | IsPowerFree k (f.eval ((m : ℕ) : ℤ))}.card

def rootCountMod (f : ℤ[X]) (n : ℕ) : ℕ := {x ∈ Finset.range n | (n : ℤ) ∣ f.eval ((x : ℕ) : ℤ)}.card

def powerFreeDensity (f : ℤ[X]) (k : ℕ) : ℝ :=
  ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) * rootCountMod f (d ^ k) / (d : ℝ) ^ k

def powerSavingExponent (r : ℕ) (A : ℝ) : ℝ := 1 / (8 * r * (|A| + 1))

def minDiscr (r H : ℕ) : ℕ := (2 * r).factorial * (r * H + 1) ^ (2 * r)

def minDiscr_2 (r H k : ℕ) : ℕ := (minDiscr r H * H) ^ k

def arithmeticExplicitInequalities_3 (r M : ℕ) : ℕ := (r + 1) ^ ((r + 1) ^ M)

def arithmeticExplicitInequalities_15 (r H N : ℕ) : ℕ := arithmeticExplicitInequalities_3 2 (4 * r * N) * ((r + 1) * (H + 1))

def minDiscr_3 (r H k N Cb : ℕ) : ℕ :=
  r + arithmeticExplicitInequalities_15 r H N * (Cb + 5 * (minDiscr_2 r H 2 * arithmeticExplicitInequalities_3 r 100)) +
    5 * (minDiscr_2 r H k * arithmeticExplicitInequalities_3 r 100)

def arithmeticExplicitInequalities_18 (r H A : ℕ) : ℕ := (3 * (r + 1) * (H + 1)) ^ (16 * r * (A + 1))

def arithmeticExplicitInequalities_37 (l₀ M : ℕ) : ℕ := 40 * (l₀ + 1) + 4 * M + 4

def arithmeticExplicitInequalities_20 (r H A : ℕ) : ℕ := arithmeticExplicitInequalities_37 (2 * H + 2) (arithmeticExplicitInequalities_18 r H A)

def arithmeticExplicitInequalities_45 (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (r H k A : ℕ) : ℕ :=
  S r H k (8 * r * (A + 1)) (Cb r H A)

def PowerFreeCountPowerSaving (C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → ∀ X : ℕ, |(powerFreeCount f k X : ℝ) - powerFreeDensity f k * X| ≤
      (C f.natDegree H k : ℝ) * (X : ℝ) ^ (1 - powerSavingExponent f.natDegree (A f.natDegree) / 2)

def arithmeticExplicitInequalities_12 (T : ℕ → ℕ → ℕ) (r : ℕ) : ℕ := T (3 * r + 1) 3

def minDiscr_4 (T : ℕ → ℕ → ℕ) (r H k : ℕ) : ℕ :=
  arithmeticExplicitInequalities_45 arithmeticExplicitInequalities_20 minDiscr_3 r H k (arithmeticExplicitInequalities_12 T r)

def Statement : Prop :=
  PowerFreeCountPowerSaving (minDiscr_4 abcStatementTower_4) (arithmeticExplicitInequalities_12 abcStatementTower_4)

end PowerFreeValuesPowerSaving
