import Mathlib

/-!
# Bridge: the further theorem `SquarefreeInShortIntervals.Statement` (squarefree numbers in short intervals) implies
# Erdős Problem 208, first part

This is a second route to `erdos_208.parts.i` (the first, from part 1 of `ExplicitAbcConsequences`, is in
`SquarefreeGapsBridge.lean`).

* `FC.Erdos208`: copy of `erdos208.s` and of the statement of `erdos_208.parts.i` from
  FormalConjectures/ErdosProblems/208.lean (Formal Conjectures commit dafc97c4); the sorry'd theorem is
  turned into `def erdos_208_parts_i_statement : Prop`. The `module`/`public`/`@[expose]` lines and the
  `@[category ...]` attribute are stripped; nothing else is changed (same text as in
  `SquarefreeGapsBridge.lean`).
* `SquarefreeInShortIntervals`: the standalone statement of
  `Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.exists_squarefree_shortInterval` (project 05), copied
  from further/statements/SquarefreeInShortIntervals.lean (the copy carries the file's sha256).

The bridge: given `ε > 0` take `a = ⌈1/ε⌉₊`, so `1/(a+1) ≤ ε`. For large `n` put `N = s n` and
`L = ⌈N^(1/(a+1))⌉₊`; then `N ≤ L^(a+1)` and `L ≤ N`, so some squarefree `m ∈ (N, N + L]` exists, hence
`s (n+1) ≤ m` and `s (n+1) − s n ≤ L ≤ N^(1/(a+1)) + 1 ≤ 2 N^ε`.
-/

namespace FC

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

end FC

section StatementCopy

-- Copy of further/statements/SquarefreeInShortIntervals.lean of the repository (sha256 607980feb80d0dc7f4389e1d95d0b92a2a82b252e445536528078ef1c9bcd431), without its import line.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Squarefree numbers in short intervals, with an explicit threshold. For all natural numbers `a`, `N`, `L`
with `N ≥ N₀(a)`, `N ≤ L ^ (a + 1)` and `L ≤ N`, some `m ∈ (N, N + L]` is squarefree; here
`N₀(a) = squarefreeShortIntervalThreshold arithmeticInProof_131 a 1` is an explicit tower-type bound.
Proved in the source as `Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.exists_squarefree_shortInterval`
(project 05). -/

noncomputable section

namespace SquarefreeInShortIntervals

open Finset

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

def SquarefreeInShortIntervalBound (N₀ : ℕ → ℕ) : Prop :=
  ∀ a N L : ℕ, N₀ a ≤ N → N ≤ L ^ (a + 1) → L ≤ N → ∃ m ∈ Ioc N (N + L), Squarefree m

def Statement : Prop :=
  SquarefreeInShortIntervalBound fun a => squarefreeShortIntervalThreshold arithmeticInProof_131 a 1

end SquarefreeInShortIntervals
end -- noncomputable section (left open at the end of the statement file)

end StatementCopy

namespace SquarefreeShortIntervalsBridge

open Filter

theorem infinite_squarefree : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite :=
  Set.Infinite.mono (fun _ hp ↦ Irreducible.squarefree (Nat.prime_iff.mp hp).irreducible)
    Nat.infinite_setOfPred_prime

theorem strictMono_nth : StrictMono (Nat.nth (Squarefree : ℕ → Prop)) :=
  Nat.nth_strictMono infinite_squarefree

/-- A squarefree number above `s n` is at least `s (n + 1)`. -/
theorem nth_succ_le {n m : ℕ} (hm : Squarefree m) (hlt : Nat.nth Squarefree n < m) :
    Nat.nth Squarefree (n + 1) ≤ m := by
  have hm' : Nat.nth Squarefree (Nat.count Squarefree m) = m := Nat.nth_count hm
  rw [← hm'] at hlt ⊢
  have : n < Nat.count Squarefree m := strictMono_nth.lt_iff_lt.1 hlt
  exact strictMono_nth.monotone (by omega)

/-- Generic form: any threshold function `N₀` for squarefree numbers in intervals `(N, N + L]` with
`N ≤ L ^ (a + 1)`, `L ≤ N` gives the first part of Erdős 208. -/
theorem erdos208_of_shortIntervals (N₀ : ℕ → ℕ)
    (hB : ∀ a N L : ℕ, N₀ a ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
      ∃ m ∈ Finset.Ioc N (N + L), Squarefree m) :
    FC.Erdos208.erdos_208_parts_i_statement := by
  intro ε hε
  set a : ℕ := ⌈1 / ε⌉₊ with ha
  set r : ℝ := 1 / ((a : ℝ) + 1) with hr
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hrε : r ≤ ε := by
    have h1 : 1 / ε ≤ (a : ℝ) := Nat.le_ceil _
    rw [hr, div_le_iff₀ ha1]
    have : 1 ≤ ε * (a : ℝ) := by
      rw [div_le_iff₀ hε] at h1; linarith
    nlinarith
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one ha1]; linarith [Nat.cast_nonneg (α := ℝ) a]
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (max (N₀ a) 1)] with n hn
  have hs : max (N₀ a) 1 ≤ Nat.nth Squarefree n := le_trans hn (strictMono_nth.id_le n)
  set N := Nat.nth Squarefree n with hNdef
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hs
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set L : ℕ := ⌈(N : ℝ) ^ r⌉₊ with hL
  have hLge : (N : ℝ) ^ r ≤ L := Nat.le_ceil _
  have hNL : N ≤ L ^ (a + 1) := by
    have h1 : ((N : ℝ) ^ r) ^ ((a : ℝ) + 1) = N := by
      rw [← Real.rpow_mul (by positivity), hr, one_div_mul_cancel ha1.ne', Real.rpow_one]
    have h2 : ((N : ℝ) ^ r) ^ ((a : ℝ) + 1) ≤ (L : ℝ) ^ ((a : ℝ) + 1) :=
      Real.rpow_le_rpow (by positivity) hLge ha1.le
    have h3 : (L : ℝ) ^ ((a : ℝ) + 1) = ((L ^ (a + 1) : ℕ) : ℝ) := by
      rw [show ((a : ℝ) + 1) = ((a + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast; ring
    have : (N : ℝ) ≤ ((L ^ (a + 1) : ℕ) : ℝ) := by rw [← h3, ← h1]; exact h2
    exact_mod_cast this
  have hLN : L ≤ N := by
    rw [hL, Nat.ceil_le]
    calc (N : ℝ) ^ r ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1r hr1
      _ = N := Real.rpow_one _
  obtain ⟨m, hmI, hmsq⟩ := hB a N L (le_trans (le_max_left _ _) hs) hNL hLN
  rw [Finset.mem_Ioc] at hmI
  have hsucc : Nat.nth Squarefree (n + 1) ≤ m := nth_succ_le hmsq hmI.1
  have hlt : Nat.nth Squarefree n < Nat.nth Squarefree (n + 1) := strictMono_nth (Nat.lt_succ_self n)
  have hgap : ((Nat.nth Squarefree (n + 1) : ℕ) : ℝ) - (N : ℝ) ≤ L := by
    have : Nat.nth Squarefree (n + 1) ≤ N + L := le_trans hsucc hmI.2
    have : ((Nat.nth Squarefree (n + 1) : ℕ) : ℝ) ≤ (N : ℝ) + L := by exact_mod_cast this
    linarith
  have hLle : (L : ℝ) ≤ (N : ℝ) ^ r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hrpow : (N : ℝ) ^ r ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hN1r hrε
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1r hε.le
  have hleft : ‖((FC.Erdos208.erdos208.s (n + 1) : ℝ) - FC.Erdos208.erdos208.s n)‖ =
      ((Nat.nth Squarefree (n + 1) : ℕ) : ℝ) - (N : ℝ) := by
    rw [Real.norm_eq_abs]
    unfold FC.Erdos208.erdos208.s
    apply abs_of_nonneg
    have : ((N : ℕ) : ℝ) < ((Nat.nth Squarefree (n + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  have hright : ‖(FC.Erdos208.erdos208.s n : ℝ) ^ ε‖ = (N : ℝ) ^ ε := by
    rw [Real.norm_eq_abs]
    exact abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [hleft, hright]
  linarith

/-- The statement implies `erdos_208.parts.i`. -/
theorem fc_erdos_208_parts_i_of_alpoge (h : SquarefreeInShortIntervals.Statement) :
    FC.Erdos208.erdos_208_parts_i_statement :=
  erdos208_of_shortIntervals _ fun a N L h1 h2 h3 => h a N L h1 h2 h3

end SquarefreeShortIntervalsBridge

#print axioms SquarefreeShortIntervalsBridge.fc_erdos_208_parts_i_of_alpoge
