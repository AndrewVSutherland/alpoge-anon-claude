import Mathlib

/-!
# Bridge: the further theorem `ExplicitAbcConsequences.Statement` and the Formal Conjectures problems on factorials

Formal Conjectures, commit `dafc97c41c5b3807281840878d096534769e7876` (13 Dec 2026):

* `FC.Nat.maxPrimeFac`: copy of `Nat.maxPrimeFac` from
  `FormalConjecturesForMathlib/Data/Nat/MaxPrimeFac.lean` (the definition, and the one lemma
  `le_maxPrimeFac` that is needed, with its proof).
* `FC.Erdos393`: copy of the def `f` and of the statements of `erdos_393` (as `erdos_393_statement`)
  and `erdos_393.variants.infinitely_often_one` (as `erdos_393_infinitely_often_one_statement`) from
  `FormalConjectures/ErdosProblems/393.lean`.
* `FC.Erdos977`: copy of the statement of `erdos_977.variants.factorial` (as
  `erdos_977_factorial_statement`) from `FormalConjectures/ErdosProblems/977.lean`.
* `FC.Erdos398`: copy of the statement of `erdos_398` (as `erdos_398_statement`) from
  `FormalConjectures/ErdosProblems/398.lean`.

Each sorry'd theorem is turned into a `def … : Prop`. Adjustments: the `open` lines of each file are
kept inside its namespace, with `Nat` written `_root_.Nat` (`open scoped _root_.Nat` in `Erdos393`,
`open _root_.Nat` in `Erdos398`), because inside `namespace FC` a plain `Nat` would refer to the
copy `FC.Nat`; inside `FC.Erdos977` the text `Nat.maxPrimeFac` resolves to the copy
`FC.Nat.maxPrimeFac` (the proofs' Mathlib has its own `Nat.maxPrimeFac`, with the same values; the
copy is used so that the FC text is unchanged); nothing else.

`ExplicitAbcConsequences`: the standalone statement of
`Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.explicitAbcConsequences` (project 05), copied
from `further/statements/ExplicitAbcConsequences.lean` (the copy carries the file's sha256).
Only parts 6 (`NatAbsLogCondition`) and 9 (`CardCondition_25`) of the conjunction are used.

Results (namespace `FactorialBridge`):
* `fc_erdos_393_of_alpoge`: `ExplicitAbcConsequences.Statement → FC.Erdos393.erdos_393_statement`.
* `fc_not_erdos_393_infinitely_often_one_of_alpoge`:
  `ExplicitAbcConsequences.Statement → ¬ FC.Erdos393.erdos_393_infinitely_often_one_statement`.
* `fc_erdos_977_factorial_of_alpoge`:
  `ExplicitAbcConsequences.Statement → FC.Erdos977.erdos_977_factorial_statement`.
* `fc_erdos_398_solutions_lt_of_alpoge` (partial result for `erdos_398`): every solution `n` of
  `n ! + 1 = m ^ 2` satisfies `n < rangeInProof_20 abcStatementTower_8 2`;
  `fc_erdos_398_iff_bounded_of_alpoge`: hence `erdos_398` is equivalent to the same equality of sets
  restricted to `n < rangeInProof_20 abcStatementTower_8 2` (a finite, if astronomically long, check).
-/

namespace FC

namespace Nat

/-- The greatest prime divisor of a natural number `n > 1`.

Takes the junk value `0` for `n = 0` and `1` for `n = 1`. -/
def maxPrimeFac (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

/-- Every prime factor of a nonzero natural number is at most its greatest prime factor. -/
lemma le_maxPrimeFac
    {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h_dvd : p ∣ n) :
    p ≤ maxPrimeFac n := by
  have hmem : p ∈ n.primeFactorsList := (_root_.Nat.mem_primeFactorsList hn).2 ⟨hp, h_dvd⟩
  have hlist : n.primeFactorsList ≠ [] := List.ne_nil_of_mem hmem
  have hn_one : n ≠ 1 := ((_root_.Nat.primeFactorsList_ne_nil n).1 hlist).ne'
  have hp_last : p ≤ n.primeFactorsList.getLast hlist :=
    (_root_.Nat.primeFactorsList_sorted n).pairwise.rel_getLast hmem
  simpa [maxPrimeFac, hn_one, List.getLastI_eq_getLast?_getD,
    List.getLast?_eq_getLast_of_ne_nil hlist] using hp_last

end Nat

namespace Erdos393

open Filter Asymptotics
open scoped _root_.Nat

/--
`f n` is $f(n)$, the minimal $m \geq 1$ such that $n! = a_1 \cdots a_t$ with
$a_1 < \cdots < a_t = a_1 + m$. The factors are recorded as a finite set
$s \subseteq [a, a + m]$ of natural numbers that contains $a = a_1$ and $a + m = a_t$. Since
$m \geq 1$ there are at least two factors, and they are positive because $n! \neq 0$.

Such a factorisation exists for $n \geq 2$. For $n \leq 1$ there is none, since $n! = 1$, and
`f n` is the junk value `0`.
-/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
    ∏ i ∈ s, i = n !}

/--
Let $f(n)$ denote the minimal $m\geq 1$ such that
$$n! = a_1\cdots a_t$$
with $a_1<\cdots <a_t=a_1+m$. What is the behaviour of $f(n)$?

We formalise the question as: does $f(n) \to \infty$? A result of Luca [Lu02] implies a positive
answer, conditional on the $abc$ conjecture (see `Erdos393.erdos_393.variants.luca`).
-/
def erdos_393_statement : Prop := Tendsto f atTop atTop

/--
Erdős and Graham [ErGr80, p. 76] write that they do not even know whether $f(n) = 1$ for infinitely
many $n$, that is, whether a factorial is the product of two consecutive integers infinitely
often.
-/
def erdos_393_infinitely_often_one_statement : Prop :=
    {n : ℕ | f n = 1}.Infinite

end Erdos393

namespace Erdos977

open Filter

/--
In [Er65b] Erdős also asks about $P(n!+1)$: is it true that $P(n!+1)/n\to\infty$? This appears to
be open still. Murty and Wong [MuWo02] proved that $P(n!+1)>(1+o(1))n\log n$ assuming the abc
conjecture.
-/
def erdos_977_factorial_statement : Prop :=
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop

end Erdos977

namespace Erdos398

open _root_.Nat

/--
**Brocard's Problem**
Does $n! + 1 = m^2$ have integer solutions other than $n = 4, 5, 7$?
-/
def erdos_398_statement : Prop := {n | ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7}

end Erdos398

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

namespace FactorialBridge

open Filter Topology
open scoped Nat
open ExplicitAbcConsequences

/-! ### Generic lemmas, for arbitrary constants -/

/-- `f n` is at least `M + 1` once the spread bound `CardCondition_25 N` applies with `m = M`. -/
theorem lt_f_of_cardCondition {N : ℕ → ℕ} (hN : CardCondition_25 N) (M n : ℕ)
    (hn : N M ≤ n) (hn2 : 2 ≤ n) : M < FC.Erdos393.f n := by
  have hne : {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
      ∏ i ∈ s, i = n !}.Nonempty := by
    refine ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_,
      Finset.prod_Ico_id_eq_factorial n⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
      exact Finset.mem_Icc.2 ⟨h1, by omega⟩
    · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
  have hmem := Nat.sInf_mem hne
  change M < sInf _
  obtain ⟨h1, a, s, hs, ha, hb, hprod⟩ := hmem
  set w := sInf {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
      ∏ i ∈ s, i = n !} with hw
  have hcard : 2 ≤ s.card := by
    have hsub : ({a, a + w} : Finset ℕ) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    have hpair : ({a, a + w} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    exact hpair ▸ Finset.card_le_card hsub
  obtain ⟨x, hx, y, hy, hxy⟩ := hN M n hn s hcard hprod
  have hx' := Finset.mem_Icc.1 (hs hx)
  have hy' := Finset.mem_Icc.1 (hs hy)
  omega

theorem tendsto_f_of_cardCondition {N : ℕ → ℕ} (hN : CardCondition_25 N) :
    FC.Erdos393.erdos_393_statement := by
  rw [FC.Erdos393.erdos_393_statement, tendsto_atTop_atTop]
  intro M
  refine ⟨max (N M) 2, fun n hn => ?_⟩
  exact (lt_f_of_cardCondition hN M n (le_of_max_le_left hn) (le_of_max_le_right hn)).le

theorem not_infinitely_often_one_of_cardCondition {N : ℕ → ℕ} (hN : CardCondition_25 N) :
    ¬ FC.Erdos393.erdos_393_infinitely_often_one_statement := by
  intro hinf
  apply hinf
  refine (Set.finite_lt_nat (max (N 1) 2)).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn ⊢
  by_contra hge
  push Not at hge
  have := lt_f_of_cardCondition hN 1 n (le_of_max_le_left hge) (le_of_max_le_right hge)
  omega

/-- `primeFactorsSup` is at most Formal Conjectures' `maxPrimeFac`. -/
theorem primeFactorsSup_le_maxPrimeFac (m : ℕ) (hm : m ≠ 0) :
    primeFactorsSup m ≤ FC.Nat.maxPrimeFac m := by
  unfold primeFactorsSup
  refine Finset.sup_le fun p hp => ?_
  have hp' := Nat.mem_primeFactors.1 hp
  exact FC.Nat.le_maxPrimeFac hm hp'.1 hp'.2.1

theorem tendsto_of_natAbsLogCondition {N : ℕ → ℕ} (hN : NatAbsLogCondition N) :
    FC.Erdos977.erdos_977_factorial_statement := by
  rw [FC.Erdos977.erdos_977_factorial_statement]
  have hlog : Tendsto (fun n : ℕ => Real.log n / 6) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop (max (N (1 : ℤ).natAbs) 1)] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have h := hN 1 one_ne_zero n (le_of_max_le_left hn)
  have habs : (((n ! : ℕ) : ℤ) + 1).natAbs = n.factorial + 1 := by
    rw [show ((n ! : ℕ) : ℤ) + 1 = ((n.factorial + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact Int.natAbs_natCast _
  rw [habs] at h
  have hle : (primeFactorsSup (n.factorial + 1) : ℝ) ≤ (FC.Nat.maxPrimeFac (n.factorial + 1) : ℝ) :=
    by exact_mod_cast primeFactorsSup_le_maxPrimeFac _ (by positivity)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [le_div_iff₀ hnpos]
  nlinarith

theorem brocard_lt_of_cardCondition {N : ℕ → ℕ} (hN : CardCondition_25 N) :
    {n | ∃ m, n ! + 1 = m ^ 2} ⊆ Set.Iio (N 2) := by
  intro n ⟨m, hm⟩
  simp only [Set.mem_Iio]
  by_contra hge
  push Not at hge
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := by
    rcases m with _ | k
    · have := Nat.factorial_pos n; simp at hm
    · exact ⟨k, rfl⟩
  have hprod : ∏ a ∈ ({k, k + 2} : Finset ℕ), a = n ! := by
    rw [Finset.prod_pair (by omega)]
    have : (k + 1) ^ 2 = k * (k + 2) + 1 := by ring
    omega
  have hcard : 2 ≤ ({k, k + 2} : Finset ℕ).card := by
    rw [Finset.card_pair (by omega)]
  obtain ⟨x, hx, y, hy, hxy⟩ := hN 2 n hge _ hcard hprod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  omega

/-! ### The bridges -/

/-- A. The statement implies `erdos_393`: $f(n) \to \infty$. -/
theorem fc_erdos_393_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    FC.Erdos393.erdos_393_statement :=
  tendsto_f_of_cardCondition h.2.2.2.2.2.2.2.2.1

/-- B. The statement refutes `erdos_393.variants.infinitely_often_one`: a factorial is the
product of two consecutive integers only finitely often. -/
theorem fc_not_erdos_393_infinitely_often_one_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    ¬ FC.Erdos393.erdos_393_infinitely_often_one_statement :=
  not_infinitely_often_one_of_cardCondition h.2.2.2.2.2.2.2.2.1

/-- C. The statement implies `erdos_977.variants.factorial`: $P(n!+1)/n \to \infty$. -/
theorem fc_erdos_977_factorial_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    FC.Erdos977.erdos_977_factorial_statement :=
  tendsto_of_natAbsLogCondition h.2.2.2.2.2.1

/-- D. Partial result for `erdos_398` (Brocard's problem): every solution of $n! + 1 = m^2$ has
`n < rangeInProof_20 abcStatementTower_8 2`, so `erdos_398` reduces to a finite check. -/
theorem fc_erdos_398_solutions_lt_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    {n | ∃ m, n ! + 1 = m ^ 2} ⊆ Set.Iio (rangeInProof_20 abcStatementTower_8 2) :=
  brocard_lt_of_cardCondition h.2.2.2.2.2.2.2.2.1

/-- D'. Consequently `erdos_398` is equivalent to its restriction to `n < rangeInProof_20 abcStatementTower_8 2`. -/
theorem fc_erdos_398_iff_bounded_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    FC.Erdos398.erdos_398_statement ↔
      {n | ∃ m, n ! + 1 = m ^ 2} ∩ Set.Iio (rangeInProof_20 abcStatementTower_8 2) = {4, 5, 7} := by
  rw [FC.Erdos398.erdos_398_statement, Set.inter_eq_left.2 (fc_erdos_398_solutions_lt_of_alpoge h)]

end FactorialBridge

#print FC.Erdos393.f
#print FC.Erdos393.erdos_393_statement
#print FC.Erdos393.erdos_393_infinitely_often_one_statement
#print FC.Erdos977.erdos_977_factorial_statement
#print FC.Erdos398.erdos_398_statement
#print axioms FactorialBridge.fc_erdos_393_of_alpoge
#print axioms FactorialBridge.fc_not_erdos_393_infinitely_often_one_of_alpoge
#print axioms FactorialBridge.fc_erdos_977_factorial_of_alpoge
#print axioms FactorialBridge.fc_erdos_398_solutions_lt_of_alpoge
#print axioms FactorialBridge.fc_erdos_398_iff_bounded_of_alpoge
