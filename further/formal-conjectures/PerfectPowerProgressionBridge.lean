import Mathlib

/-!
# Bridge: the further theorem `PerfectPowerProgressions.Statement` and Erdős Problem 672 (partial)

Erdős Problem 672 asks whether the product of a `k`-term arithmetic progression `n, n + d, …` of positive
integers with `(n, d) = 1` and `k ≥ 4` can be a perfect power `q ^ l`, `l > 1`. Formal Conjectures states
the question as `erdos_672 : ∃ᵉ (k ≥ 4) (l > 1), ¬ Erdos672With k l` (existence of such a product; Erdős
believed there is none). This file does not decide it. It proves the partial result that every such product
with `(k, l) ≠ (4, 2)` has `n, d, k, q, l` all at most the source's explicit bound `B`; in particular
`Erdos672With k l` holds whenever `k > B` or `l > B` (and `(k, l) ≠ (4, 2)`, the case of Euler's theorem,
which the statement does not cover), so the question is reduced to a finite search.

* `FC.Set.IsAPOfLengthWith`: copy of `Set.IsAPOfLengthWith` from
  FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean; `FC.Erdos672`: copies of `Erdos672With` and of
  the statement of `erdos_672` (as `erdos_672_statement`, not used below) from
  FormalConjectures/ErdosProblems/672.lean. Formal Conjectures commit dafc97c4. Adjustment: inside
  `FC.Erdos672` the name `Set.IsAPOfLengthWith` resolves to the copy `FC.Set.IsAPOfLengthWith`; no other
  change.
* `PerfectPowerProgressions`: the standalone statement of
  `Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.perfectPowerProgression_bounded` (project 05), copied
  from further/statements/PerfectPowerProgressions.lean (the copy carries the file's sha256).
-/

namespace FC

def Set.IsAPOfLengthWith {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

namespace Erdos672

/-- Erdős problem 672 conjectures that the below holds for any $k ≥ 4$ and $l > 1$. -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

/--
Can the product of an arithmetic progression of positive integers $n, n + d, ..., n + (k - 1)d$
of length $k ≥ 4$, with $(n, d) = 1$, be a perfect power?
-/
def erdos_672_statement : Prop :=
    ∃ᵉ (k ≥ 4) (l > 1), ¬ Erdos672With k l

end Erdos672

end FC

section StatementCopy

-- Copy of further/statements/PerfectPowerProgressions.lean of the repository (sha256 e9bb6b33a663ab035c8684136e98e57130781cbe0f78908ef55fe4ee92bf197e), without its import line.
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

end StatementCopy

namespace PerfectPowerProgressionBridge

open PerfectPowerProgressions

/-- The Finset of an arithmetic progression `{n + i d : i < k}` (in the sense of `IsAPOfLengthWith`) has
product `progressionProduct n d k`. -/
theorem prod_eq_progressionProduct {s : Finset ℕ} {k n d : ℕ} (hd : 0 < d)
    (hs : FC.Set.IsAPOfLengthWith (s : Set ℕ) k n d) :
    ∏ i ∈ s, i = progressionProduct n d k := by
  have hinj : Set.InjOn (fun i : ℕ => n + i * d) (Finset.range k : Set ℕ) := by
    intro i _ j _ hij
    have : i * d = j * d := by simpa using hij
    exact Nat.eq_of_mul_eq_mul_right hd this
  have hseq : s = (Finset.range k).image (fun i : ℕ => n + i * d) := by
    apply Finset.coe_injective
    rw [hs.2]
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      smul_eq_mul, Nat.cast_lt]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  rw [hseq, Finset.prod_image hinj]
  rfl

/-- Every counterexample to `Erdos672With k l` with `(k, l) ≠ (4, 2)` is bounded by the source's constant. -/
theorem counterexample_bounded (h : PerfectPowerProgressions.Statement) {k l : ℕ} (hk : 4 ≤ k)
    (hl : 1 < l) (hkl : ¬ (k = 4 ∧ l = 2)) {s : Finset ℕ} {n d q : ℕ} (hn : n > 0) (hd : d > 0)
    (hgcd : n.gcd d = 1) (hs : FC.Set.IsAPOfLengthWith (s : Set ℕ) k n d) (hq : ∏ i ∈ s, i = q ^ l) :
    n ≤ powerProgressionBound arithmeticInProof_271 ∧ d ≤ powerProgressionBound arithmeticInProof_271 ∧
      k ≤ powerProgressionBound arithmeticInProof_271 ∧ q ≤ powerProgressionBound arithmeticInProof_271 ∧
        l ≤ powerProgressionBound arithmeticInProof_271 := by
  have hpp : IsPerfectPowerProgression n d k q l :=
    ⟨hn, hd, hgcd, hl, (prod_eq_progressionProduct hd hs).symm.trans hq⟩
  exact h n d k q l hpp (by omega)

/-- Partial result on Erdős 672: `Erdos672With k l` holds whenever `k` or `l` exceeds the source's bound
(for `k ≥ 4`, `l > 1`, `(k, l) ≠ (4, 2)`). -/
theorem fc_erdos672With_of_alpoge (h : PerfectPowerProgressions.Statement) (k l : ℕ) (hk : 4 ≤ k)
    (hl : 1 < l) (hkl : ¬ (k = 4 ∧ l = 2))
    (hbig : powerProgressionBound arithmeticInProof_271 < k ∨
      powerProgressionBound arithmeticInProof_271 < l) :
    FC.Erdos672.Erdos672With k l := by
  intro s _ n hn d hd hgcd hs q hq
  obtain ⟨-, -, hk', -, hl'⟩ := counterexample_bounded h hk hl hkl hn hd hgcd hs hq
  omega

/-- The bound in the form of the Formal Conjectures statement: a counterexample to Erdős's belief, i.e. a
witness for `erdos_672`, either is a case `(k, l) = (4, 2)` (excluded by Euler's theorem) or has
`k, l ≤ B`. -/
theorem fc_erdos_672_witness_bounded_of_alpoge (h : PerfectPowerProgressions.Statement) :
    FC.Erdos672.erdos_672_statement →
      ¬ FC.Erdos672.Erdos672With 4 2 ∨
        ∃ k l, 4 ≤ k ∧ k ≤ powerProgressionBound arithmeticInProof_271 ∧ 1 < l ∧
          l ≤ powerProgressionBound arithmeticInProof_271 ∧ ¬ FC.Erdos672.Erdos672With k l := by
  rintro ⟨k, hk, l, hl, hne⟩
  by_cases hkl : k = 4 ∧ l = 2
  · obtain ⟨rfl, rfl⟩ := hkl; exact Or.inl hne
  · refine Or.inr ⟨k, l, hk, ?_, hl, ?_, hne⟩
    · by_contra hc; exact hne (fc_erdos672With_of_alpoge h k l hk hl hkl (Or.inl (by omega)))
    · by_contra hc; exact hne (fc_erdos672With_of_alpoge h k l hk hl hkl (Or.inr (by omega)))

end PerfectPowerProgressionBridge

#print axioms PerfectPowerProgressionBridge.counterexample_bounded
#print axioms PerfectPowerProgressionBridge.fc_erdos672With_of_alpoge
#print axioms PerfectPowerProgressionBridge.fc_erdos_672_witness_bounded_of_alpoge
