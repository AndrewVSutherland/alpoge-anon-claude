import Mathlib

/-!
# Bridge: part 1 of `ExplicitAbcConsequences.Statement` (moments of gaps between squarefree numbers)
implies Erdős Problems 208 (first part) and 145

* `FC.Nat.squarefree_infinite`: copy of `Nat.squarefree_infinite` from
  FormalConjecturesForMathlib/Data/Nat/Squarefree.lean (Formal Conjectures commit dafc97c4), which
  `Erdos145.A` uses; it is placed in `namespace FC.Nat` so that the copied text
  `Nat.squarefree_infinite` below resolves to it. Its proof is rewritten (the original uses
  `Nat.Prime.squarefree`, another FormalConjecturesForMathlib lemma); the statement is unchanged.
* `FC.Erdos208`: copy of `erdos208.s` and of the statement of `erdos_208.parts.i` from
  FormalConjectures/ErdosProblems/208.lean (commit dafc97c4); the sorry'd theorem is turned into
  `def erdos_208_parts_i_statement : Prop`.
* `FC.Erdos145`: copy of `s`, `A` and of the statement of `erdos_145` from
  FormalConjectures/ErdosProblems/145.lean (commit dafc97c4); the sorry'd theorem is turned into
  `def erdos_145_statement : Prop`.
* `ExplicitAbcConsequences`: the standalone statement of the internal theorem
  `Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.explicitAbcConsequences` (project 05),
  copied from `further/statements/ExplicitAbcConsequences.lean` (the copy carries the
  file's sha256). Only part 1, `SquarefreeGapMomentRate`, is used.

The `module`/`public`/`@[expose]` lines and the `@[category ...]` attributes are stripped; nothing
else in the Formal Conjectures text is changed.
-/

namespace FC

namespace Nat

theorem squarefree_infinite : Set.Infinite { n : ℕ | Squarefree n } :=
  Set.Infinite.mono (fun _ hp ↦ Irreducible.squarefree (Nat.prime_iff.mp hp).irreducible)
    Nat.infinite_setOfPred_prime

end Nat

namespace Erdos208

open Filter Real

/-- The sequence of squarefree numbers, denoted by `s` as in Erdős problem 208. -/
noncomputable def erdos208.s : ℕ → ℕ := Nat.nth Squarefree

open erdos208

/--
Let $s_1 < s_2 < \dots$ be the sequence of squarefree numbers. Is it true that
for any $\epsilon > 0$ and large $n$, $s_{n+1} - s_n \ll_\epsilon s_n^\epsilon$?
-/
def erdos_208_parts_i_statement : Prop :=
    ∀ ε > (0 : ℝ), (fun n => (s (n + 1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ)^ε)

end Erdos208

namespace Erdos145

open Filter
open scoped Topology

/-- Let $s_1 < s_2 < \cdots$ be the sequence of squarefree numbers. -/
noncomputable abbrev s (n : ℕ) : ℕ := Nat.nth Squarefree n

/-- Let $A(x)$ denote the set of indices $n$ for which $s_n \leq x$. -/
noncomputable abbrev A (x : ℝ) : Finset ℕ :=
  (Finset.Icc 0 ⌊x⌋₊).preimage s (Nat.nth_injective Nat.squarefree_infinite).injOn

/--
Let $s_1 < s_2 < \cdots$ be the sequence of squarefree numbers. Is it true that, for any
$\alpha\geq 0$,
$$
\lim_{x\to\infty} \frac{1}{x}\sum_{s_n\leq x}(s_{n+1}-s_n)^\alpha
$$
exists?
-/
def erdos_145_statement : Prop :=
    ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β)

end Erdos145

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

namespace SquarefreeGapsBridge

open Filter Topology ExplicitAbcConsequences

theorem infinite_squarefree : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite :=
  FC.Nat.squarefree_infinite

theorem strictMono_nth : StrictMono (Nat.nth (Squarefree : ℕ → Prop)) :=
  Nat.nth_strictMono infinite_squarefree

/-- The gap as a real number. -/
theorem gap_cast (n : ℕ) :
    (squarefreeGap n : ℝ) = (Nat.nth Squarefree (n + 1) : ℝ) - Nat.nth Squarefree n := by
  unfold squarefreeGap nthSquarefree
  rw [Nat.cast_sub (strictMono_nth (Nat.lt_succ_self n)).le]

theorem gap_pos (n : ℕ) : (0 : ℝ) < squarefreeGap n := by
  rw [gap_cast, sub_pos]
  exact_mod_cast strictMono_nth (Nat.lt_succ_self n)

/-- The index set of the moment sums: `n < count Squarefree (N + 1)` iff `s n ≤ N`. -/
theorem mem_range_count_iff (n N : ℕ) :
    n ∈ Finset.range (Nat.count Squarefree (N + 1)) ↔ Nat.nth Squarefree n ≤ N := by
  rw [Finset.mem_range, ← not_le, Nat.count_le_iff_le_nth infinite_squarefree]
  omega

/-! ### Erdős 208, first part -/

theorem erdos208_of_rate (c : ℕ → ℕ → ℕ) (h : SquarefreeGapMomentRate c) :
    FC.Erdos208.erdos_208_parts_i_statement := by
  intro ε hε
  have hA0 : 0 < 1 / ε := by positivity
  obtain ⟨L, hL, -⟩ := h ⌈1 / ε⌉₊ (1 / ε) hA0 (Nat.le_ceil _)
  have hev : ∀ᶠ N in atTop, squarefreeGapMoment (1 / ε) N ≤ L + 1 :=
    hL.eventually (ge_mem_nhds (by linarith))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  refine Asymptotics.IsBigO.of_bound ((|L| + 1) ^ ε) ?_
  filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
  have hs : max N0 1 ≤ Nat.nth Squarefree n := le_trans hn (strictMono_nth.id_le n)
  set N := Nat.nth Squarefree n with hNdef
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hs
    exact_mod_cast this
  -- the single gap is bounded by the whole moment sum
  have hmem : n ∈ Finset.range (Nat.count Squarefree (N + 1)) :=
    (mem_range_count_iff n N).2 le_rfl
  have hsingle : (squarefreeGap n : ℝ) ^ (1 / ε) ≤
      ∑ k ∈ Finset.range (Nat.count Squarefree (N + 1)), (squarefreeGap k : ℝ) ^ (1 / ε) :=
    Finset.single_le_sum (f := fun k => (squarefreeGap k : ℝ) ^ (1 / ε))
      (fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hmem
  have hsum : ∑ k ∈ Finset.range (Nat.count Squarefree (N + 1)), (squarefreeGap k : ℝ) ^ (1 / ε) =
      N * squarefreeGapMoment (1 / ε) N := by
    unfold squarefreeGapMoment
    field_simp
  have hM : squarefreeGapMoment (1 / ε) N ≤ |L| + 1 :=
    le_trans (hN0 N (le_trans (le_max_left _ _) hs)) (by linarith [le_abs_self L])
  have hbound : (squarefreeGap n : ℝ) ^ (1 / ε) ≤ N * (|L| + 1) := by
    rw [hsum] at hsingle
    exact le_trans hsingle (mul_le_mul_of_nonneg_left hM hNpos.le)
  have hg0 : (0 : ℝ) ≤ squarefreeGap n := (gap_pos n).le
  have hgeq : ((squarefreeGap n : ℝ) ^ (1 / ε)) ^ ε = squarefreeGap n := by
    have := Real.rpow_rpow_inv hg0 (one_div_pos.2 hε).ne'
    rw [one_div, inv_inv] at this
    rwa [one_div]
  have hkey : (squarefreeGap n : ℝ) ≤ (|L| + 1) ^ ε * (N : ℝ) ^ ε := by
    calc (squarefreeGap n : ℝ) = ((squarefreeGap n : ℝ) ^ (1 / ε)) ^ ε := hgeq.symm
      _ ≤ ((N : ℝ) * (|L| + 1)) ^ ε :=
          Real.rpow_le_rpow (Real.rpow_nonneg hg0 _) hbound hε.le
      _ = (|L| + 1) ^ ε * (N : ℝ) ^ ε := by
          rw [Real.mul_rpow hNpos.le (by positivity), mul_comm]
  have hleft : ‖((FC.Erdos208.erdos208.s (n + 1) : ℝ) - FC.Erdos208.erdos208.s n)‖ =
      (squarefreeGap n : ℝ) := by
    rw [Real.norm_eq_abs]
    unfold FC.Erdos208.erdos208.s
    rw [← gap_cast]
    exact abs_of_nonneg hg0
  have hright : ‖(FC.Erdos208.erdos208.s n : ℝ) ^ ε‖ = (N : ℝ) ^ ε := by
    rw [Real.norm_eq_abs]
    exact abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [hleft, hright]
  exact hkey

/-! ### Erdős 145 -/

/-- If the moment of order `α` converges along the integers, Erdős's normalised sum converges
along the reals to the same limit. -/
theorem fc145_of_tendsto (α L : ℝ) (h : Tendsto (squarefreeGapMoment α) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ FC.Erdos145.A x,
      ((FC.Erdos145.s (n + 1) : ℝ) - FC.Erdos145.s n) ^ α) atTop (𝓝 L) := by
  have h1 : Tendsto (fun x : ℝ => ((⌊x⌋₊ : ℝ) / x) * squarefreeGapMoment α ⌊x⌋₊) atTop
      (𝓝 (1 * L)) :=
    tendsto_nat_floor_div_atTop.mul (h.comp tendsto_nat_floor_atTop)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hN : (1 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hNpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < x := by linarith
  have hset : FC.Erdos145.A x = Finset.range (Nat.count Squarefree (⌊x⌋₊ + 1)) := by
    ext n
    rw [mem_range_count_iff, Finset.mem_preimage, Finset.mem_Icc]
    simp
  rw [hset]
  have hterm : ∑ n ∈ Finset.range (Nat.count Squarefree (⌊x⌋₊ + 1)),
      ((FC.Erdos145.s (n + 1) : ℝ) - FC.Erdos145.s n) ^ α =
      ∑ n ∈ Finset.range (Nat.count Squarefree (⌊x⌋₊ + 1)), (squarefreeGap n : ℝ) ^ α := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [gap_cast]
  rw [hterm]
  unfold squarefreeGapMoment
  field_simp

/-- The moment of order `0` (the counting function of the squarefree numbers divided by `N`)
converges: the rate in `SquarefreeGapMomentRate` is uniform in the exponent `A ∈ (0, 1]`, and
for fixed `N` the moment is continuous in `A`. -/
theorem tendsto_moment_zero (c : ℕ → ℕ → ℕ) (h : SquarefreeGapMomentRate c) :
    ∃ L, Tendsto (squarefreeGapMoment 0) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨squarefreeGapRate c 1 j, fun n hn => ?_⟩
  set R := squarefreeGapRate c 1 j
  have key : ∀ A : ℝ, 0 < A → A ≤ 1 →
      |squarefreeGapMoment A n - squarefreeGapMoment A R| ≤ 2 / ((j : ℝ) + 1) := by
    intro A hA hA1
    obtain ⟨L, -, hr⟩ := h 1 A hA (by simpa using hA1)
    have h1 := hr j n hn
    have h2 := hr j R le_rfl
    calc |squarefreeGapMoment A n - squarefreeGapMoment A R|
        = |(squarefreeGapMoment A n - L) - (squarefreeGapMoment A R - L)| := by ring_nf
      _ ≤ |squarefreeGapMoment A n - L| + |squarefreeGapMoment A R - L| := abs_sub _ _
      _ ≤ 1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1) := add_le_add h1 h2
      _ = 2 / ((j : ℝ) + 1) := by ring
  have hcont : ∀ N : ℕ, Continuous (fun A : ℝ => squarefreeGapMoment A N) := by
    intro N
    unfold squarefreeGapMoment
    refine Continuous.div_const (continuous_finsetSum _ fun k _ => ?_) _
    exact continuous_iff_continuousAt.2 fun b => Real.continuousAt_const_rpow (gap_pos k).ne'
  have hF : Continuous (fun A : ℝ => |squarefreeGapMoment A n - squarefreeGapMoment A R|) :=
    ((hcont n).sub (hcont R)).abs
  have hlim : Tendsto (fun A : ℝ => |squarefreeGapMoment A n - squarefreeGapMoment A R|)
      (𝓝[>] 0) (𝓝 (|squarefreeGapMoment 0 n - squarefreeGapMoment 0 R|)) :=
    (hF.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : |squarefreeGapMoment 0 n - squarefreeGapMoment 0 R| ≤ 2 / ((j : ℝ) + 1) := by
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with A hA
    exact key A hA.1 hA.2.le
  rw [Real.dist_eq]
  have h2 : 2 / ((j : ℝ) + 1) = 2 * (1 / ((j : ℝ) + 1)) := by ring
  linarith

theorem erdos145_of_rate (c : ℕ → ℕ → ℕ) (h : SquarefreeGapMomentRate c) :
    FC.Erdos145.erdos_145_statement := by
  intro α hα
  rcases (show (0 : ℝ) ≤ α from hα).eq_or_lt with h0 | hpos
  · subst h0
    obtain ⟨L, hL⟩ := tendsto_moment_zero c h
    exact ⟨L, fc145_of_tendsto 0 L hL⟩
  · obtain ⟨L, hL, -⟩ := h ⌈α⌉₊ α hpos (Nat.le_ceil α)
    exact ⟨L, fc145_of_tendsto α L hL⟩

/-- Part 1 of `ExplicitAbcConsequences.Statement` implies `Erdos208.erdos_208.parts.i`. -/
theorem fc_erdos_208_parts_i_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    FC.Erdos208.erdos_208_parts_i_statement :=
  erdos208_of_rate _ h.1

/-- Part 1 of `ExplicitAbcConsequences.Statement` implies `Erdos145.erdos_145`. -/
theorem fc_erdos_145_of_alpoge (h : ExplicitAbcConsequences.Statement) :
    FC.Erdos145.erdos_145_statement :=
  erdos145_of_rate _ h.1

end SquarefreeGapsBridge

#print FC.Erdos208.erdos_208_parts_i_statement
#print FC.Erdos145.erdos_145_statement
#print axioms SquarefreeGapsBridge.fc_erdos_208_parts_i_of_alpoge
#print axioms SquarefreeGapsBridge.fc_erdos_145_of_alpoge
