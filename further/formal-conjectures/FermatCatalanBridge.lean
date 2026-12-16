import Mathlib

/-!
# Bridge: the further theorem `FourTermMixedExponents.Statement` and the Fermat–Catalan, Darmon–Granville and Beal
# statements of Formal Conjectures (partial results for exponents at least 7)

These are partial results, not the Formal Conjectures statements themselves. The statement bounds the
terms of a four-term equation `∑ cᵢ xᵢ ^ kᵢ = 0` (exponents `≥ 7`, no vanishing term or pair of terms,
`gcd(x) = 1`) by `(3 |c₀c₁c₂c₃|) ^ ack 13 29`. A solution of `a ^ m + b ^ n = c ^ k` with `gcd(a, b, c) = 1`
is such a sum with coefficients `(1, 1, 2, -2)` and bases `(a, a, b, c)`:
`a ^ m + a ^ m + 2 b ^ n - 2 c ^ k = 0`. So, when `m, n, k ≥ 7`, each of `a ^ m`, `b ^ n`, `c ^ k` is at most
`B = 12 ^ ack 13 29`. This gives:

* `fc_fermatCatalan_large_exponents_le_of_alpoge`, `fc_fermatCatalan_large_exponents_finite_of_alpoge`:
  the part of Formal Conjectures' `FermatCatalanSet` that comes from solutions with all three exponents `≥ 7`
  is bounded by `B` in each coordinate, hence finite. The gap to `fermatCatalanConjecture` is exactly the
  solutions with some exponent `≤ 6` (such as the known ones with exponents `(2, 3, 7)`, `(2, 3, 8)`,
  `(2, 3, 9)`, `(2, 9, 3)`, …), about which nothing is proved here.
* `fc_darmon_granville_large_exponents_of_alpoge`: the conclusion of `fermat_catalan.variants.darmon_granville`
  (a solved theorem) for all `m, n, k ≥ 7`, with an explicit bound `max B 2` on `a, b, c` (the `2` covers the
  degenerate triple `a = b = c = 2`, which the Formal Conjectures set admits because `{a, b, c}` is a set).
* `fc_beal_large_exponents_of_alpoge`: Beal's conjecture for exponents `≥ 7` and `C ^ z > B`.

Sources (Formal Conjectures commit dafc97c4):
* `FC.FermatCatalanConjecture`: copies of `FermatCatalanSet'`, `FermatCatalanSet`, `fermatCatalanConjecture`
  and of the statement of `fermat_catalan.variants.darmon_granville` (as `darmon_granville_statement`, binders
  turned into `∀`/`→`) from FormalConjectures/Wikipedia/FermatCatalanConjecture.lean, with its
  `open scoped Function`. No adjustment was needed.
* `FC.BealConjecture`: copy of `bealConjecture` from FormalConjectures/Wikipedia/BealConjecture.lean. No
  adjustment was needed.
* `FourTermMixedExponents`: the standalone statement of
  `Arithmetic.SubIffFamCondition.fourTermMixedExponents_natAbs_le` (project 12), copied from
  further/statements/FourTermMixedExponents.lean (the copy carries the file's sha256).
-/

open scoped Function

namespace FC.FermatCatalanConjecture

/--
The set of solutions to the Fermat-Catalan Conjecture, i.e. the
set of solutions $(a,b,c,m,n,k)$ to the equation $a^m + b^n = c^k$
where $\frac 1 m + \frac 1 n + \frac 1 k < 1$.
-/
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
    { f : Fin 6 → ℕ |
        (∀ i, 0 < f i) ∧
        (({0, 1, 2} : Set <| Fin 6).Pairwise (Nat.Coprime on f)) ∧
        (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
        ∑ i ∈ Finset.Icc 3 5, (1 / f i : ℝ) < 1 }

def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
    (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

/-- The proposition that the Fermat-Catalan Conjecture is true. -/
def fermatCatalanConjecture : Prop :=
  FermatCatalanSet.Finite

/--
By the **Darmon-Granville** theorem,
for any fixed choice of positive integers m, n and k satisfying $\frac 1 m + \frac 1 n + \frac 1 k < 1$,
only finitely many coprime triples $(a, b, c)$ solving $a^m + b^n = c^k$ exist.
-/
def darmon_granville_statement : Prop :=
    ∀ (m n k : ℕ), 0 < m → 0 < n → 0 < k →
    (1 / m : ℝ) + 1 / n + 1 / k < 1 →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a^m + b^n = c^k ∧
      ({a, b, c} : Set _).Pairwise Nat.Coprime}.Finite

end FC.FermatCatalanConjecture

namespace FC.BealConjecture

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

end FC.BealConjecture

section StatementCopy

-- Copy of further/statements/FourTermMixedExponents.lean of the repository (sha256 a780993f909d994e467734b5a40f8e449a0d24eba5f8c586346cddfadd69171f), without its import line.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Four-term equations with mixed exponents at least 7: for c, x ∈ ℤ⁴ and exponents kᵢ ≥ 7 such that the four terms
cᵢxᵢ^kᵢ sum to zero with no term and no sum of two terms vanishing (`IsNondegenerateZeroSum`), and with
gcd(x₀, …, x₃) = 1, every term satisfies |cᵢxᵢ^kᵢ| ≤ (3|c₀c₁c₂c₃|)^(ack 13 29). The exponents may differ and may be 8;
the terms are bounded, not the exponents. The hypotheses are explicit arguments of the internal theorem.
Proved in the source as `Arithmetic.SubIffFamCondition.fourTermMixedExponents_natAbs_le` (project 12). -/

namespace FourTermMixedExponents

section
noncomputable section
open Classical

def IsNondegenerateZeroSum {R : Type} [AddCommGroup R] (s : Fin 4 → R) : Prop :=
  ∑ i, s i = 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i + s j ≠ 0

end
end

def Statement : Prop :=
  ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ), (∀ i, 7 ≤ k i) → IsNondegenerateZeroSum (fun i => c i * x i ^ k i) →
    Finset.univ.gcd x = 1 → ∀ i : Fin 4, (c i * x i ^ k i).natAbs ≤ (3 * (∏ j, c j).natAbs) ^ ack 13 29

end FourTermMixedExponents

end StatementCopy

namespace FermatCatalanBridge

open FourTermMixedExponents

/-- The bound `B = (3 · 4) ^ ack 13 29` that the statement gives for the coefficients `(1, 1, 2, -2)`. -/
def bound : ℕ := (3 * 4) ^ ack 13 29

/-- The generic step: a solution of `a ^ m + b ^ n = c ^ k` in positive integers with `gcd(a, b, c) = 1` and
`m, n, k ≥ 7` has all three terms at most `bound`. -/
theorem terms_le (h : FourTermMixedExponents.Statement) {a b c m n k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hm : 7 ≤ m) (hn : 7 ≤ n) (hk : 7 ≤ k) (heq : a ^ m + b ^ n = c ^ k)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) :
    a ^ m ≤ bound ∧ b ^ n ≤ bound ∧ c ^ k ≤ bound := by
  set cf : Fin 4 → ℤ := ![1, 1, 2, -2] with hcf
  set x : Fin 4 → ℤ := ![(a : ℤ), a, b, c] with hx
  set kk : Fin 4 → ℕ := ![m, m, n, k] with hkk
  have heqZ : (a : ℤ) ^ m + (b : ℤ) ^ n = (c : ℤ) ^ k := by exact_mod_cast heq
  have hA : 0 < (a : ℤ) ^ m := by positivity
  have hB : 0 < (b : ℤ) ^ n := by positivity
  have hkk7 : ∀ i, 7 ≤ kk i := by
    intro i; fin_cases i <;> simp [hkk] <;> omega
  have hnd : IsNondegenerateZeroSum (fun i => cf i * x i ^ kk i) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_four, hcf, hx, hkk]
      simp
      linear_combination 2 * heqZ
    · intro i; fin_cases i <;> simp [hcf, hx, hkk] <;> omega
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [hcf, hx, hkk] at hij ⊢ <;> intro hcon <;> linarith
  have hgcd : Finset.univ.gcd x = 1 := by
    set g := Finset.univ.gcd x with hgdef
    have hdvd : ∀ i, g ∣ x i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
    have h0 : g.natAbs ∣ a := by simpa [hx] using Int.natAbs_dvd_natAbs.2 (hdvd 0)
    have h2 : g.natAbs ∣ b := by simpa [hx] using Int.natAbs_dvd_natAbs.2 (hdvd 2)
    have h3 : g.natAbs ∣ c := by simpa [hx] using Int.natAbs_dvd_natAbs.2 (hdvd 3)
    have h1 : g.natAbs ∣ 1 := hg ▸ Nat.dvd_gcd (Nat.dvd_gcd h0 h2) h3
    have hu : IsUnit g := Int.isUnit_iff_natAbs_eq.2 (Nat.dvd_one.1 h1)
    have hn := Finset.normalize_gcd (s := (Finset.univ : Finset (Fin 4))) (f := x)
    rw [← hgdef] at hn
    rw [← hn, normalize_eq_one]
    exact hu
  have hprod : (∏ j, cf j).natAbs = 4 := by
    simp [Fin.prod_univ_four, hcf]
  have h0 := h cf x kk hkk7 hnd hgcd 0
  have h2 := h cf x kk hkk7 hnd hgcd 2
  have h3 := h cf x kk hkk7 hnd hgcd 3
  rw [hprod] at h0 h2 h3
  unfold bound
  generalize (3 * 4) ^ ack 13 29 = E at h0 h2 h3 ⊢
  simp [hcf, hx, hkk, Int.natAbs_mul, Int.natAbs_pow] at h0 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Each base is at most its power, for a positive exponent. -/
theorem le_of_pow_le {a m B : ℕ} (hm : 0 < m) (h : a ^ m ≤ B) : a ≤ B := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Nat.zero_le _
  · exact le_trans (Nat.le_self_pow (by omega) a) h

/-- Fermat–Catalan for exponents `≥ 7`: every element of `FermatCatalanSet` coming from a solution with all
three exponents `≥ 7` has all coordinates at most `bound`. -/
theorem fc_fermatCatalan_large_exponents_le_of_alpoge (h : FourTermMixedExponents.Statement)
    (f : Fin 6 → ℕ) (hf : f ∈ FC.FermatCatalanConjecture.FermatCatalanSet') (h3 : 7 ≤ f 3)
    (h4 : 7 ≤ f 4) (h5 : 7 ≤ f 5) :
    f 0 ^ f 3 ≤ bound ∧ f 1 ^ f 4 ≤ bound ∧ f 2 ^ f 5 ≤ bound := by
  obtain ⟨hpos, hpw, heq, -⟩ := hf
  have hcop : Nat.Coprime (f 0) (f 1) := hpw (by simp) (by simp) (by decide)
  have hg : Nat.gcd (Nat.gcd (f 0) (f 1)) (f 2) = 1 := by
    rw [hcop.gcd_eq_one]; exact Nat.gcd_one_left _
  exact terms_le h (hpos 0) (hpos 1) (hpos 2) h3 h4 h5 heq hg

/-- Hence that part of `FermatCatalanSet` is finite. -/
theorem fc_fermatCatalan_large_exponents_finite_of_alpoge (h : FourTermMixedExponents.Statement) :
    ((fun f : Fin 6 → ℕ => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) ''
      {f ∈ FC.FermatCatalanConjecture.FermatCatalanSet' | 7 ≤ f 3 ∧ 7 ≤ f 4 ∧ 7 ≤ f 5}).Finite := by
  refine ((Set.finite_Iic bound).prod ((Set.finite_Iic bound).prod (Set.finite_Iic bound))).subset ?_
  rintro _ ⟨f, ⟨hf, h3, h4, h5⟩, rfl⟩
  obtain ⟨b0, b1, b2⟩ := fc_fermatCatalan_large_exponents_le_of_alpoge h f hf h3 h4 h5
  exact ⟨b0, b1, b2⟩

/-- In the degenerate case `a = b = c` of the Darmon–Granville set, `a ^ m + a ^ n = a ^ k` forces `a ≤ 2`. -/
theorem le_two_of_pow_add_pow_eq_pow {a m n k : ℕ} (ha : 0 < a) (h : a ^ m + a ^ n = a ^ k) : a ≤ 2 := by
  by_contra hlt
  push Not at hlt
  have ha2 : 1 < a := by omega
  -- symmetric in `m`, `n`; reduce to `m ≤ n`
  wlog hmn : m ≤ n generalizing m n
  · exact this (by rw [add_comm]; exact h) (by omega)
  have hkn : n < k := by
    have : a ^ n < a ^ k := by
      have : 0 < a ^ m := by positivity
      omega
    exact (Nat.pow_lt_pow_iff_right (by omega)).1 this
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_lt (lt_of_le_of_lt hmn hkn)
  have hpos : 0 < a ^ m := by positivity
  have h' : 1 + a ^ e = a ^ (f + 1) := by
    have : a ^ m * (1 + a ^ e) = a ^ m * a ^ (f + 1) := by
      rw [mul_add, mul_one, ← pow_add, ← pow_add]
      convert h using 2
    exact Nat.eq_of_mul_eq_mul_left hpos this
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have : a ≤ a ^ (f + 1) := Nat.le_self_pow (by omega) a
    simp at h'
    omega
  · have h1 : a ∣ a ^ (f + 1) := dvd_pow_self a (by omega)
    have h2 : a ∣ a ^ e := dvd_pow_self a (by omega)
    rw [← h'] at h1
    have : a ∣ 1 := (Nat.dvd_add_right h2).1 (by rwa [add_comm] at h1)
    have := Nat.le_of_dvd one_pos this
    omega

/-- Darmon–Granville for exponents `≥ 7` (the conclusion of `fermat_catalan.variants.darmon_granville`
for all `m, n, k ≥ 7`), with the explicit bound `max bound 2` on `a, b, c`. -/
theorem fc_darmon_granville_large_exponents_of_alpoge (h : FourTermMixedExponents.Statement)
    (m n k : ℕ) (hm : 7 ≤ m) (hn : 7 ≤ n) (hk : 7 ≤ k) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a^m + b^n = c^k ∧
      ({a, b, c} : Set _).Pairwise Nat.Coprime}.Finite := by
  refine ((Set.finite_Iic (max bound 2)).prod
    ((Set.finite_Iic (max bound 2)).prod (Set.finite_Iic (max bound 2)))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, heq, hpw⟩
  simp only [Set.mem_prod, Set.mem_Iic]
  by_cases habc : a = b ∧ b = c
  · obtain ⟨rfl, rfl⟩ := habc
    have := le_two_of_pow_add_pow_eq_pow ha heq
    omega
  · have hg : Nat.gcd (Nat.gcd a b) c = 1 := by
      have hdab : Nat.gcd (Nat.gcd a b) c ∣ a :=
        (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
      have hdb : Nat.gcd (Nat.gcd a b) c ∣ b :=
        (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
      have hdc : Nat.gcd (Nat.gcd a b) c ∣ c := Nat.gcd_dvd_right _ _
      by_cases hab : a = b
      · subst hab
        have hac : a ≠ c := fun h' => habc ⟨rfl, h'⟩
        have hco : Nat.Coprime a c := hpw (by simp) (by simp) hac
        exact Nat.eq_one_of_dvd_one (hco ▸ Nat.dvd_gcd hdab hdc)
      · have hco : Nat.Coprime a b := hpw (by simp) (by simp) hab
        exact Nat.eq_one_of_dvd_one (hco ▸ Nat.dvd_gcd hdab hdb)
    obtain ⟨b0, b1, b2⟩ := terms_le h ha hb hc hm hn hk heq hg
    exact ⟨le_max_of_le_left (le_of_pow_le (by omega) b0),
      le_max_of_le_left (le_of_pow_le (by omega) b1), le_max_of_le_left (le_of_pow_le (by omega) b2)⟩

/-- Beal's conjecture (as `FC.BealConjecture.bealConjecture`, `A ^ x + B ^ y = C ^ z` forces a common
factor) for exponents `≥ 7` and `C ^ z > bound`. -/
theorem fc_beal_large_exponents_of_alpoge (h : FourTermMixedExponents.Statement) :
    ∀ {A B C x y z : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 7 ≤ x → 7 ≤ y → 7 ≤ z →
      A ^ x + B ^ y = C ^ z → bound < C ^ z → 1 < Finset.gcd {A, B, C} id := by
  intro A B C x y z hA hB hC hx hy hz heq hbig
  have hgeq : Finset.gcd {A, B, C} id = Nat.gcd (Nat.gcd A B) C := by
    simp [Finset.gcd_insert, Nat.gcd_assoc]
    rfl
  rw [hgeq]
  by_contra hle
  push Not at hle
  have hne : Nat.gcd (Nat.gcd A B) C ≠ 0 := by
    intro h0; rw [Nat.gcd_eq_zero_iff] at h0; exact hC h0.2
  have hg : Nat.gcd (Nat.gcd A B) C = 1 := by omega
  have := (terms_le h (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB) (Nat.pos_of_ne_zero hC) hx hy hz
    heq hg).2.2
  omega

end FermatCatalanBridge

#print axioms FermatCatalanBridge.fc_fermatCatalan_large_exponents_le_of_alpoge
#print axioms FermatCatalanBridge.fc_fermatCatalan_large_exponents_finite_of_alpoge
#print axioms FermatCatalanBridge.fc_darmon_granville_large_exponents_of_alpoge
#print axioms FermatCatalanBridge.fc_beal_large_exponents_of_alpoge
