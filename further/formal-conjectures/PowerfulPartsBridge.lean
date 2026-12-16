import Mathlib

/-!
# Bridge: the further theorem `ExplicitAbcConsequences.Statement` and Erdős problems 367, 935 and 366 (powerful parts)

* `FC`: copies from Formal Conjectures, commit dafc97c4 (13 Dec 2026), each sorry'd theorem turned into a
  `def … : Prop`:
  - `FC.Nat.Full`, `FC.Nat.Powerful`: `Nat.Full`, `Nat.Powerful` from
    FormalConjecturesForMathlib/Data/Nat/Full.lean;
  - `FC.Erdos367.B` and `FC.Erdos367.erdos_367_parts_i_statement` (= statement of `Erdos367.erdos_367.parts.i`)
    from FormalConjectures/ErdosProblems/367.lean;
  - `FC.Erdos935.erdos_935_parts_i_statement` (= statement of `Erdos935.erdos_935.parts.i`) from
    FormalConjectures/ErdosProblems/935.lean;
  - `FC.Erdos366.erdos_366_statement` (= `Erdos366.erdos_366`) and
    `FC.Erdos366.erdos_366_variants_weaker_statement` (= `Erdos366.erdos_366.variants.weaker`) from
    FormalConjectures/ErdosProblems/366.lean.
  Adjustment (meaning unchanged): Formal Conjectures writes `(2).Full`, `(3).Full`, which resolves to its
  `Nat.Full` by dot notation; the proofs' Mathlib has no `Nat.Full`, and dot notation does not see `FC.Nat.Full`,
  so these are written `Nat.Full 2`, `Nat.Full 3` (inside `namespace FC`, i.e. `FC.Nat.Full 2`, …).
  Nothing else was changed (attributes, `module`/`public`/`@[expose]` lines and docstrings of the
  unused declarations dropped).
* `ExplicitAbcConsequences`: the standalone statement of
  `Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.explicitAbcConsequences` (project 05), copied
  from `further/statements/ExplicitAbcConsequences.lean` (the copy carries the file's sha256).
  Only its parts 2 (`IocCondition …`)
  and 5 (`PrimeConditionCondition_13 …`) are used.

Bridge theorems (namespace `PowerfulPartsBridge`):
* `fc_erdos_367_parts_i_of_alpoge`: `ExplicitAbcConsequences.Statement → FC.Erdos367.erdos_367_parts_i_statement`;
* `fc_erdos_935_parts_i_of_alpoge`: `ExplicitAbcConsequences.Statement → FC.Erdos935.erdos_935_parts_i_statement`;
* `erdos_366_le_of_alpoge`, `erdos_366_iff_of_alpoge`, `erdos_366_variants_weaker_le_of_alpoge`,
  `erdos_366_variants_weaker_iff_of_alpoge`: partial results (not Formal Conjectures statements): every
  solution of either existence question of Erdős 366 is at most
  `arithmeticExplicitInequalities_29 abcStatementTower_8`, so each question is equivalent to a finite search.
-/

namespace FC

namespace Nat

/--
A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of $n$,
the $k$-th power $p^k$ also divides $n$.
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/--
A [Powerful number](https://en.wikipedia.org/wiki/Powerful_number) is a natural number $n$ where
for every prime divisor $p$, $p^2$ divides $n$.
Powerful numbers are also known as "squareful", "square-full", or "$2$-full".
-/
abbrev Powerful : ℕ → Prop := Full 2

end Nat

open Asymptotics Filter

namespace Erdos367

/--
`B r n` is the $r$-full part of $n$: the product of prime powers $p^a \| n$ with $a \geq r$.
-/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

/--
Let $B_2(n)$ be the $2$-full part of $n$ (that is, $B_2(n)=n/n'$ where $n'$ is the product of all
primes that divide $n$ exactly once). Is it true that, for every fixed $k \geq 1$,
$\prod_{n \leq m < n+k} B_2(m) \ll n^{2+o(1)}$?
-/
def erdos_367_parts_i_statement : Prop := ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)

end Erdos367

namespace Erdos935

/--
For any integer $n=\prod p^{k_p}$ let $Q_2(n)$ be the powerful part of $n$, so that
$$Q_2(n) = \prod_{\substack{p\\ k_p\geq 2}}p^{k_p}.$$
Is it true that, for every $\epsilon>0$ and $\ell\geq 1$, if $n$ is sufficiently large then
$$Q_2(n(n+1)\cdots(n+\ell))<n^{2+\epsilon}?$$

A problem of Erdős [Er76d, p. 32], who writes that if this is true then it seems very difficult to
prove. This is the first part.
-/
def erdos_935_parts_i_statement : Prop :=
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)

end Erdos935

namespace Erdos366

/--
Are there any $2$-full $n$ such that $n+1$ is $3$-full?
-/
def erdos_366_statement : Prop := ∃ n > 0, Nat.Full 2 n ∧ Nat.Full 3 (n + 1)

/--
Are there any consecutive pairs of $3$-full integers?
-/
def erdos_366_variants_weaker_statement : Prop :=
    ∃ n > 0, Nat.Full 3 n ∧ Nat.Full 3 (n + 1)

end Erdos366

end FC

section StatementCopy

-- Copy of further/statements/ExplicitAbcConsequences.lean of the repository (sha256 2d75eb08e9a3a697f89eeaa3c13a7de21fd6271e35dd915e9eee8e278533edf3), without its import line.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Ten explicit integer consequences of abc, with tower-type constants, as one conjunction: (1) the moments of
the gaps between consecutive squarefree numbers converge, with an explicit rate; then explicit bounds for the
powerful parts of products of consecutive integers, for the number of consecutive powerful pairs, for cube-full
`n` with `n + 2` cube-full, for powerful numbers next to cube-full ones, for the largest prime factors of `n! + b`
and of `aⁿ + b`, for `S`-parts of polynomial values, and for factorials as products of close numbers; (10) for
`X ≥ X₀`, at least `(log X) / 10` primes `p ≤ X`, `p ≠ 5`, have `p ^ 2 ∤ F_(p - (p/5))` (non-Wall–Sun–Sun primes).
Proved in the source as `Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.explicitAbcConsequences`
(project 05). -/

noncomputable section

namespace ExplicitAbcConsequences

open Polynomial Filter Topology

open scoped Nat

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def abcStatementTower_8 (n : ℕ) : ℕ := tower 3 (36 * n + 180)

def abcStatementTower_4 (q t : ℕ) : ℕ := tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

def PrimeCondition_6 (n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

def ArithmeticAbelianHeightsCondition_11 (k n : ℕ) : Prop := 0 < n ∧ ∀ l : ℕ, l.Prime → l ∣ n → l ^ k ∣ n

def primeFactorsSup (m : ℕ) : ℕ := m.primeFactors.sup id

noncomputable def nthSquarefree (n : ℕ) : ℕ := Nat.nth Squarefree n

noncomputable def squarefreeGap (n : ℕ) : ℕ := nthSquarefree (n + 1) - nthSquarefree n

noncomputable def squarefreeGapMoment (A : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (Nat.count Squarefree (N + 1)), (squarefreeGap n : ℝ) ^ A) / N

def primeFactorsFactorization_2 (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors with 2 ≤ m.factorization p, p ^ m.factorization p

def idealInProof_18 (S : Finset ℕ) (m : ℕ) : ℕ := ∏ p ∈ S with p.Prime, p ^ m.factorization p

def wallSunSunIndex (p : ℕ) : ℕ := if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1

def arithmeticExplicitInequalities_4 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := 3 ^ (d * T (d + 1) j * (1 + H))

def factorialInProof_60 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  arithmeticExplicitInequalities_4 T k (Nat.factorial (k + 1)) j + 1

def arithmeticExplicitInequalities_30 (c : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ := c k (2 * j + 1) ^ 2 * (k + 1) ^ (2 * k)

def factorialInProof_71 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  arithmeticExplicitInequalities_30 (factorialInProof_60 T) k j

def arithmeticExplicitInequalities_31 (R : ℕ → ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := (d + 1) * H * R d H j

def arithmeticExplicitInequalities_13 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := arithmeticExplicitInequalities_31 (arithmeticExplicitInequalities_4 T) d H j

def arithmeticExplicitInequalities_7 (c : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := (4 ^ (60 * k) * c (60 * k) 1) ^ 2 + 1

def arithmeticExplicitInequalities_22 (k : ℕ) : ℕ := (60 * k) ^ 2 + 100

def arithmeticExplicitInequalities_6 (k : ℕ) : ℕ := 2 * arithmeticExplicitInequalities_22 k ^ k + 5 * (1200 * k) ^ k

def factorialInProof_82 (g j : ℕ) : ℕ :=
  128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g +
    8 * (j + 1) * Nat.factorial (8 * (g + 1) * (j + 1) + 1) ^ 2

def arithmeticExplicitInequalities_26 (a j : ℕ) : ℕ := 8 * 2 ^ (a + 3) * (2 * arithmeticExplicitInequalities_6 (a + 2)) * (j + 1) + 1

def squarefreeGapRate (c : ℕ → ℕ → ℕ) (a j : ℕ) : ℕ :=
  8 * (j + 1) * arithmeticExplicitInequalities_7 c (a + 2) ^ (a + 1) +
    ∑ g ∈ Finset.range (arithmeticExplicitInequalities_26 a j + 1),
      factorialInProof_82 g (2 * (j + 1) * arithmeticExplicitInequalities_26 a j ^ (a + 1))

def SquarefreeGapMomentRate (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∃ L : ℝ, Tendsto (squarefreeGapMoment A) atTop (𝓝 L) ∧
    ∀ j N : ℕ, squarefreeGapRate c a j ≤ N → |squarefreeGapMoment A N - L| ≤ 1 / ((j : ℝ) + 1)

def IocCondition (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (primeFactorsFactorization_2 m : ℝ)) ≤ (C k j : ℝ) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1))

def CastRingHomSeparableCondition_15 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℕ) (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      (idealInProof_18 S (f.eval m).natAbs : ℝ) ≤
        ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) * (C f.natDegree H j : ℝ) *
          |(m : ℝ)| ^ (1 + 1 / ((j : ℝ) + 1))

def arithmeticExplicitInequalities_29 (K : ℕ → ℕ) : ℕ := (K 9 + 1) ^ 14

def PrimeConditionCondition_13 (B : ℕ) : Prop :=
  ∀ n m : ℕ, PrimeCondition_6 n → ArithmeticAbelianHeightsCondition_11 3 m → (m = n + 1 ∨ n = m + 1) → n ≤ B

def arithmeticExplicitInequalities_14 (K : ℕ → ℕ) (j : ℕ) : ℕ := 16 * K (5 * j + 4) ^ 4 * (10 * j + 11)

def arithmeticExplicitInequalities_21 (K : ℕ → ℕ) : ℕ := (5 * K 9) ^ 4

def PrimeConditionNcardCondition (C : ℕ → ℕ) : Prop :=
  ∀ j x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ PrimeCondition_6 n ∧ PrimeCondition_6 (n + 1)}.ncard : ℝ) ≤
      (C j : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def ArithmeticExplicitInequalities (B : ℕ) : Prop := ∀ n : ℕ, ArithmeticAbelianHeightsCondition_11 3 n → ArithmeticAbelianHeightsCondition_11 3 (n + 2) → n ≤ B

def arithmeticExplicitInequalities_8 (K₀ B : ℕ) : ℕ := B + 1 + 2400 * ((K₀ + 1) * B ^ 3) ^ 2

def arithmeticExplicitInequalities_10 (K₀ a B : ℕ) : ℕ := B + 2 * ((K₀ + 1) * B ^ 3 * a ^ 2)

def arithmeticExplicitInequalities_27 (m k : ℕ) : ℕ := (1 + k * m) ^ k

def arithmeticExplicitInequalities_25 (m k K₀ : ℕ) : ℕ :=
  (1 + arithmeticExplicitInequalities_27 m k) *
    ((K₀ + 1) ^ k * (arithmeticExplicitInequalities_27 m k * k ^ k) ^ (k + 1)) ^ k

def arithmeticExplicitInequalities_24 (k : ℕ) : ℕ := 4 ^ ((k + 1) * k)

def arithmeticExplicitInequalities_19 (m k K₀ : ℕ) : ℕ :=
  4 * arithmeticExplicitInequalities_25 m k K₀ * arithmeticExplicitInequalities_24 k ^ 2 + 2 * k ^ k

def rangeInProof_20 (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range (m + 2), arithmeticExplicitInequalities_19 m k (K (k - 1))

def NatAbsLogCondition (N : ℕ → ℕ) : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N b.natAbs ≤ n →
    (n : ℝ) * Real.log n ≤ 6 * (primeFactorsSup ((n ! : ℤ) + b).natAbs : ℝ)

def NatAbsCondition_3 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N a b.natAbs ≤ n →
    n ≤ 8 * primeFactorsSup ((a : ℤ) ^ n + b).natAbs

def CardCondition_25 (N : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, N m ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card → ∏ a ∈ s, a = n ! →
    ∃ a ∈ s, ∃ b ∈ s, a + m < b

def arithmeticExplicitInequalities_28 (k : ℕ) : ℕ := (3600 * k) ^ 2

def arithmeticExplicitInequalities_35 (C : ℕ) : ℕ := 27 * (48 * C + 101)

def nonWallSunSunThreshold (k : ℕ) : ℕ := 2 ^ (arithmeticExplicitInequalities_35 (arithmeticExplicitInequalities_28 k) + 2)

def NonWallSunSunBound (c X₀ : ℕ) : Prop :=
  ∀ X : ℕ, X₀ ≤ X →
    Real.log X ≤
      (c : ℝ) * ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (wallSunSunIndex p)}.ncard : ℝ)

def Statement : Prop :=
  SquarefreeGapMomentRate (factorialInProof_60 abcStatementTower_4) ∧ IocCondition (factorialInProof_71 abcStatementTower_4) ∧
    PrimeConditionNcardCondition (arithmeticExplicitInequalities_14 abcStatementTower_8) ∧ ArithmeticExplicitInequalities (arithmeticExplicitInequalities_21 abcStatementTower_8) ∧
    PrimeConditionCondition_13 (arithmeticExplicitInequalities_29 abcStatementTower_8) ∧
    NatAbsLogCondition (arithmeticExplicitInequalities_8 (abcStatementTower_8 0)) ∧
    NatAbsCondition_3 (arithmeticExplicitInequalities_10 (abcStatementTower_8 0)) ∧ CastRingHomSeparableCondition_15 (arithmeticExplicitInequalities_13 abcStatementTower_4) ∧
    CardCondition_25 (rangeInProof_20 abcStatementTower_8) ∧
    NonWallSunSunBound 10 (nonWallSunSunThreshold (abcStatementTower_8 63))

end ExplicitAbcConsequences
end -- noncomputable section (left open at the end of the statement file)

end StatementCopy

namespace PowerfulPartsBridge

open ExplicitAbcConsequences Filter Topology

/-! ## The `2`-full part -/

/-- The project's `primeFactorsFactorization_2` is Formal Conjectures' `Erdos367.B 2`. -/
theorem primeFactorsFactorization_2_eq (m : ℕ) :
    primeFactorsFactorization_2 m = FC.Erdos367.B 2 m := by
  unfold primeFactorsFactorization_2 FC.Erdos367.B
  rw [Nat.support_factorization]

theorem B_pos (r m : ℕ) : 0 < FC.Erdos367.B r m := by
  unfold FC.Erdos367.B
  refine Finset.prod_pos fun i hi => pow_pos ?_ _
  have hi' : i ∈ m.primeFactors := by
    rw [← Nat.support_factorization]; exact (Finset.mem_filter.1 hi).1
  exact (Nat.prime_of_mem_primeFactors hi').pos

theorem factorization_B2 (x p : ℕ) :
    (FC.Erdos367.B 2 x).factorization p = if 2 ≤ x.factorization p then x.factorization p else 0 := by
  unfold FC.Erdos367.B
  rw [Nat.factorization_prod fun i hi => pow_ne_zero _ ?_]
  · rw [Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (g := fun i => if p = i then x.factorization i else 0)]
    · rw [Finset.sum_ite_eq]
      simp only [Finset.mem_filter, Finsupp.mem_support_iff]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.2 h2
      · exact absurd ⟨by omega, h2⟩ h1
      · rfl
    · intro i hi
      have hi' : i ∈ x.primeFactors := by
        rw [← Nat.support_factorization]; exact (Finset.mem_filter.1 hi).1
      have hip := Nat.prime_of_mem_primeFactors hi'
      rw [Nat.factorization_pow, Finsupp.smul_apply, hip.factorization, Finsupp.single_apply]
      by_cases hpi : i = p
      · subst hpi; simp
      · simp [hpi, Ne.symm hpi]
  · have hi' : i ∈ x.primeFactors := by
      rw [← Nat.support_factorization]; exact (Finset.mem_filter.1 hi).1
    exact (Nat.prime_of_mem_primeFactors hi').ne_zero

/-- `B₂(ab) ≤ B₂(a) B₂(b) gcd(a, b)²`. -/
theorem B2_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    FC.Erdos367.B 2 (a * b) ≤ FC.Erdos367.B 2 a * FC.Erdos367.B 2 b * Nat.gcd a b ^ 2 := by
  have hg : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)).ne'
  have hR : FC.Erdos367.B 2 a * FC.Erdos367.B 2 b * Nat.gcd a b ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (B_pos 2 a).ne' (B_pos 2 b).ne') (pow_ne_zero _ hg)
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hR)
  rw [← Nat.factorization_le_iff_dvd (B_pos 2 _).ne' hR, Finsupp.le_def]
  intro p
  rw [Nat.factorization_mul (mul_ne_zero (B_pos 2 a).ne' (B_pos 2 b).ne') (pow_ne_zero _ hg),
    Nat.factorization_mul (B_pos 2 a).ne' (B_pos 2 b).ne', Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, factorization_B2, factorization_B2,
    factorization_B2, Nat.factorization_mul ha hb, Nat.factorization_gcd ha hb, Finsupp.add_apply,
    Finsupp.inf_apply, smul_eq_mul]
  have := min_le_left (a.factorization p) (b.factorization p)
  have := min_le_right (a.factorization p) (b.factorization p)
  rcases le_total (a.factorization p) (b.factorization p) with h | h
  · rw [min_eq_left h]; split_ifs <;> omega
  · rw [min_eq_right h]; split_ifs <;> omega

/-- In a window of consecutive integers the gcd of the next one with the product so far is
at most `L ^ L`. -/
theorem gcd_window (n L : ℕ) : Nat.gcd (∏ i ∈ Finset.range L, (n + i)) (n + L) ≤ L ^ L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have hdvd : ∀ t, Nat.gcd (n + L) (∏ i ∈ Finset.range t, (n + i)) ∣
      ∏ i ∈ Finset.range t, Nat.gcd (n + L) (n + i) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact (gcd_mul_dvd_mul_gcd (n + L) _ _).trans (Nat.mul_dvd_mul ih dvd_rfl)
  have hpos : 0 < ∏ i ∈ Finset.range L, Nat.gcd (n + L) (n + i) :=
    Finset.prod_pos fun i _ => Nat.gcd_pos_of_pos_left _ (by omega)
  rw [Nat.gcd_comm]
  refine (Nat.le_of_dvd hpos (hdvd L)).trans ?_
  have := Finset.prod_le_pow_card (Finset.range L) (fun i => Nat.gcd (n + L) (n + i)) L ?_
  · simpa using this
  · intro i hi
    have hi : i < L := Finset.mem_range.1 hi
    have h1 : Nat.gcd (n + L) (n + i) ∣ L - i := by
      have := Nat.dvd_sub (Nat.gcd_dvd_left (n + L) (n + i)) (Nat.gcd_dvd_right (n + L) (n + i))
      rwa [show n + L - (n + i) = L - i by omega] at this
    exact (Nat.le_of_dvd (by omega) h1).trans (by omega)

/-- `B₂` of a product of `L` consecutive positive integers is at most a constant (depending only on `L`)
times the product of their `B₂`. -/
theorem B2_window (L : ℕ) : ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n →
    FC.Erdos367.B 2 (∏ i ∈ Finset.range L, (n + i)) ≤ K * ∏ i ∈ Finset.range L, FC.Erdos367.B 2 (n + i) := by
  induction L with
  | zero => exact ⟨1, fun n _ => by simp [FC.Erdos367.B]⟩
  | succ L ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K * (L ^ L) ^ 2, fun n hn => ?_⟩
    have hP : ∏ i ∈ Finset.range L, (n + i) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by omega
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc FC.Erdos367.B 2 ((∏ i ∈ Finset.range L, (n + i)) * (n + L))
        ≤ FC.Erdos367.B 2 (∏ i ∈ Finset.range L, (n + i)) * FC.Erdos367.B 2 (n + L) *
            Nat.gcd (∏ i ∈ Finset.range L, (n + i)) (n + L) ^ 2 := B2_mul_le hP (by omega)
      _ ≤ (K * ∏ i ∈ Finset.range L, FC.Erdos367.B 2 (n + i)) * FC.Erdos367.B 2 (n + L) *
            (L ^ L) ^ 2 := by
          gcongr
          · exact hK n hn
          · exact gcd_window n L
      _ = K * (L ^ L) ^ 2 * ((∏ i ∈ Finset.range L, FC.Erdos367.B 2 (n + i)) * FC.Erdos367.B 2 (n + L)) := by
          ring

/-! ## From the project's `IocCondition` -/

/-- The window `[n, n + k)` written as `(n - 1, n - 1 + k]`. -/
theorem prod_Ico_le (C : ℕ → ℕ → ℕ) (h : IocCondition C) (k j n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ((∏ m ∈ Finset.Ico n (n + k), FC.Erdos367.B 2 m : ℕ) : ℝ) ≤
      (C k j : ℝ) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1)) := by
  have hI : Finset.Ico n (n + k) = Finset.Ioc (n - 1) (n - 1 + k) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
  have h1 := h k hk j (n - 1) (by omega)
  rw [hI, Nat.cast_prod]
  simp only [← primeFactorsFactorization_2_eq]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) (by positivity)

/-- `IocCondition C` implies Erdős 367 (i). -/
theorem erdos_367_parts_i_of_iocCondition (C : ℕ → ℕ → ℕ) (h : IocCondition C) :
    FC.Erdos367.erdos_367_parts_i_statement := by
  intro k hk
  set P : ℕ → ℝ := fun n => ((∏ m ∈ Finset.Ico n (n + k), FC.Erdos367.B 2 m : ℕ) : ℝ) with hPdef
  have hP1 : ∀ n, 1 ≤ P n := fun n => by
    simp only [hPdef]
    exact_mod_cast Finset.prod_pos fun m _ => B_pos 2 m
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have key : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Real.log (P n) / Real.log n - 2 < ε := by
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    filter_upwards [hlog.eventually_gt_atTop (2 * |Real.log (C k j : ℝ)| / ε),
      eventually_ge_atTop 2] with n hn hn2
    have hPle := prod_Ico_le C h k j n hk hn2
    have hnpos : (0 : ℝ) < n := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
                                   linarith
    have hlogn : 0 < Real.log n := lt_of_le_of_lt (by positivity) hn
    have hrpow : 0 < (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1)) := Real.rpow_pos_of_pos hnpos _
    have hc : 0 < (C k j : ℝ) := by
      rcases (Nat.cast_nonneg (C k j) : (0 : ℝ) ≤ C k j).eq_or_lt with h0 | h0
      · have := hP1 n; rw [← h0, zero_mul] at hPle; linarith
      · exact h0
    have h1 : Real.log (P n) ≤ Real.log (C k j : ℝ) + (2 + 1 / ((j : ℝ) + 1)) * Real.log n := by
      rw [← Real.log_rpow hnpos, ← Real.log_mul hc.ne' hrpow.ne']
      exact Real.log_le_log (by linarith [hP1 n]) hPle
    have h2 : 2 * |Real.log (C k j : ℝ)| < ε * Real.log n := by
      rw [div_lt_iff₀ hε] at hn; linarith
    have h3 := le_abs_self (Real.log (C k j : ℝ))
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hlogn]
    nlinarith
  refine ⟨fun n => max 0 (Real.log (P n) / Real.log n - 2), ?_, ?_⟩
  · refine (Asymptotics.isLittleO_one_iff ℝ).2 ?_
    exact tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (le_max_left _ _),
      fun a ha => (key a ha).mono fun n hn => max_lt ha hn⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hnpos : (0 : ℝ) < n := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
                                   linarith
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have hPpos : 0 < P n := lt_of_lt_of_le one_pos (hP1 n)
    show P n ≤ (n : ℝ) ^ (2 + max 0 (Real.log (P n) / Real.log n - 2))
    rw [Real.rpow_def_of_pos hnpos, ← Real.exp_log hPpos]
    refine Real.exp_le_exp.2 ?_
    rw [Real.exp_log hPpos]
    have := le_max_right 0 (Real.log (P n) / Real.log n - 2)
    have h4 : Real.log (P n) / Real.log n ≤ 2 + max 0 (Real.log (P n) / Real.log n - 2) := by linarith
    rw [div_le_iff₀ hlogn] at h4
    linarith

/-- `IocCondition C` implies Erdős 935 (i). -/
theorem erdos_935_parts_i_of_iocCondition (C : ℕ → ℕ → ℕ) (h : IocCondition C) :
    FC.Erdos935.erdos_935_parts_i_statement := by
  intro ε hε ℓ hℓ
  obtain ⟨K, hK⟩ := B2_window (ℓ + 1)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε - 1 / ((j : ℝ) + 1))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop ((K : ℝ) * C (ℓ + 1) j), eventually_ge_atTop 2] with n hn hn2
  have hnpos : (0 : ℝ) < n := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
                                 linarith
  have hprod : ∏ m ∈ Finset.Icc n (n + ℓ), m = ∏ i ∈ Finset.range (ℓ + 1), (n + i) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range,
      show n + ℓ + 1 - n = ℓ + 1 by omega]
  have hB : ∏ i ∈ Finset.range (ℓ + 1), FC.Erdos367.B 2 (n + i) =
      ∏ m ∈ Finset.Ico n (n + (ℓ + 1)), FC.Erdos367.B 2 m := by
    rw [Finset.prod_Ico_eq_prod_range, show n + (ℓ + 1) - n = ℓ + 1 by omega]
  have h1 : (FC.Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℝ) ≤
      (K : ℝ) * ((∏ m ∈ Finset.Ico n (n + (ℓ + 1)), FC.Erdos367.B 2 m : ℕ) : ℝ) := by
    rw [hprod, ← hB]
    exact_mod_cast hK n (by omega)
  have h2 := prod_Ico_le C h (ℓ + 1) j n (by omega) hn2
  have hrpow : 0 < (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1)) := Real.rpow_pos_of_pos hnpos _
  have hsplit : (n : ℝ) ^ (2 + ε) =
      (n : ℝ) ^ (ε - 1 / ((j : ℝ) + 1)) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1)) := by
    rw [← Real.rpow_add hnpos]; ring_nf
  calc (FC.Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℝ)
      ≤ (K : ℝ) * ((C (ℓ + 1) j : ℝ) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    _ = ((K : ℝ) * C (ℓ + 1) j) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1)) := by ring
    _ < (n : ℝ) ^ (ε - 1 / ((j : ℝ) + 1)) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right hn hrpow
    _ = (n : ℝ) ^ (2 + ε) := hsplit.symm

/-! ## From the project's `PrimeConditionCondition_13` -/

theorem primeCondition_6_of_full_two {n : ℕ} (hn : 0 < n) (h : FC.Nat.Full 2 n) : PrimeCondition_6 n :=
  ⟨hn, fun p hp hpn => h p (Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩)⟩

theorem full_two_of_full_three {n : ℕ} (h : FC.Nat.Full 3 n) : FC.Nat.Full 2 n :=
  fun p hp => (pow_dvd_pow p (by norm_num)).trans (h p hp)

theorem cond11_of_full_three {n : ℕ} (hn : 0 < n) (h : FC.Nat.Full 3 n) :
    ArithmeticAbelianHeightsCondition_11 3 n :=
  ⟨hn, fun l hl hln => h l (Nat.mem_primeFactors.2 ⟨hl, hln, by omega⟩)⟩

theorem erdos_366_le_of_cond (B : ℕ) (h : PrimeConditionCondition_13 B) :
    ∀ n > 0, FC.Nat.Full 2 n ∧ FC.Nat.Full 3 (n + 1) → n ≤ B := fun n hn ⟨h2, h3⟩ =>
  h n (n + 1) (primeCondition_6_of_full_two hn h2) (cond11_of_full_three (by omega) h3) (Or.inl rfl)

theorem erdos_366_variants_weaker_le_of_cond (B : ℕ) (h : PrimeConditionCondition_13 B) :
    ∀ n > 0, FC.Nat.Full 3 n ∧ FC.Nat.Full 3 (n + 1) → n ≤ B := fun n hn ⟨h3, h3'⟩ =>
  erdos_366_le_of_cond B h n hn ⟨full_two_of_full_three h3, h3'⟩

/-! ## The bridges -/

/-- A. The statement implies Erdős 367 (i). -/
theorem fc_erdos_367_parts_i_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    FC.Erdos367.erdos_367_parts_i_statement :=
  erdos_367_parts_i_of_iocCondition _ h.2.1

/-- B. The statement implies Erdős 935 (i). -/
theorem fc_erdos_935_parts_i_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    FC.Erdos935.erdos_935_parts_i_statement :=
  erdos_935_parts_i_of_iocCondition _ h.2.1

/-- C. (Partial, Erdős 366.) Every `n > 0` with `n` `2`-full and `n + 1` `3`-full is at most the explicit
constant `arithmeticExplicitInequalities_29 abcStatementTower_8`. -/
theorem erdos_366_le_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    ∀ n > 0, FC.Nat.Full 2 n ∧ FC.Nat.Full 3 (n + 1) →
      n ≤ arithmeticExplicitInequalities_29 abcStatementTower_8 :=
  erdos_366_le_of_cond _ h.2.2.2.2.1

/-- C'. (Partial, Erdős 366.) The question `erdos_366` is a finite search. -/
theorem erdos_366_iff_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    FC.Erdos366.erdos_366_statement ↔
      ∃ n ∈ Finset.Icc 1 (arithmeticExplicitInequalities_29 abcStatementTower_8),
        FC.Nat.Full 2 n ∧ FC.Nat.Full 3 (n + 1) := by
  constructor
  · rintro ⟨n, hn, hf⟩
    exact ⟨n, Finset.mem_Icc.2 ⟨hn, erdos_366_le_of_alpoge h n hn hf⟩, hf⟩
  · rintro ⟨n, hn, hf⟩
    exact ⟨n, (Finset.mem_Icc.1 hn).1, hf⟩

/-- D. (Partial, Erdős 366, weaker variant.) Every `n > 0` with `n` and `n + 1` both `3`-full is at most
the same explicit constant. -/
theorem erdos_366_variants_weaker_le_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    ∀ n > 0, FC.Nat.Full 3 n ∧ FC.Nat.Full 3 (n + 1) →
      n ≤ arithmeticExplicitInequalities_29 abcStatementTower_8 :=
  erdos_366_variants_weaker_le_of_cond _ h.2.2.2.2.1

/-- D'. (Partial, Erdős 366, weaker variant.) The question is a finite search. -/
theorem erdos_366_variants_weaker_iff_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    FC.Erdos366.erdos_366_variants_weaker_statement ↔
      ∃ n ∈ Finset.Icc 1 (arithmeticExplicitInequalities_29 abcStatementTower_8),
        FC.Nat.Full 3 n ∧ FC.Nat.Full 3 (n + 1) := by
  constructor
  · rintro ⟨n, hn, hf⟩
    exact ⟨n, Finset.mem_Icc.2 ⟨hn, erdos_366_variants_weaker_le_of_alpoge h n hn hf⟩, hf⟩
  · rintro ⟨n, hn, hf⟩
    exact ⟨n, (Finset.mem_Icc.1 hn).1, hf⟩

end PowerfulPartsBridge

#print FC.Erdos367.erdos_367_parts_i_statement
#print FC.Erdos935.erdos_935_parts_i_statement
#print axioms PowerfulPartsBridge.fc_erdos_367_parts_i_of_alpoge
#print axioms PowerfulPartsBridge.fc_erdos_935_parts_i_of_alpoge
#print axioms PowerfulPartsBridge.erdos_366_le_of_alpoge
#print axioms PowerfulPartsBridge.erdos_366_iff_of_alpoge
#print axioms PowerfulPartsBridge.erdos_366_variants_weaker_le_of_alpoge
#print axioms PowerfulPartsBridge.erdos_366_variants_weaker_iff_of_alpoge
