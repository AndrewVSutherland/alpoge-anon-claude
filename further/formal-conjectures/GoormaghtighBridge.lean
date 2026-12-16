import Mathlib

/-!
# Bridge: the further theorem `GoormaghtighEquation.Statement` bounds every Goormaghtigh number

This is a partial result towards the Formal Conjectures statement `Goormaghtigh.goormaghtigh_conjecture`
(every Goormaghtigh number is 31 or 8191), not that statement: it proves that every Goormaghtigh number
in the sense of Formal Conjectures is at most `repunit T T`, for the source's explicit `T`, so the conjecture
is reduced to a finite (astronomically large) check.

* `FC.Goormaghtigh`: copies of `Goormaghtigh.repunit`, `Goormaghtigh.IsGoormaghtighNumber` and of the
  statement of `Goormaghtigh.goormaghtigh_conjecture` (as `goormaghtigh_conjecture_statement`, not used
  below) from FormalConjectures/Wikipedia/Goormaghtigh.lean (Formal Conjectures commit dafc97c4). No
  adjustment was needed.
* `GoormaghtighEquation`: the standalone statement of
  `Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.goormaghtigh_bounded` (project 05), copied from
  `further/statements/GoormaghtighEquation.lean` (the copy carries the file's sha256).

The bridge uses only `GoormaghtighBound T`: given two repunit representations of `N` in bases
`b₁ < b₂` with at least three digits, the representation in the smaller base has more digits, so
`(b₁, b₂, d₁, d₂)` is an `IsGoormaghtighSolution` and all four are `≤ T`; hence `N ≤ repunit T T`.
-/

namespace FC.Goormaghtigh

/-- The repunit with `digits` digits in the given base, expressed without division. -/
def repunit (base digits : ℕ) : ℕ :=
  ∑ i ∈ Finset.range digits, base ^ i

/-- A number having repunit representations of at least three digits in two distinct bases. -/
def IsGoormaghtighNumber (N : ℕ) : Prop :=
  ∃ base₁ base₂ digits₁ digits₂ : ℕ,
    2 ≤ base₁ ∧ 2 ≤ base₂ ∧ base₁ ≠ base₂ ∧
      3 ≤ digits₁ ∧ 3 ≤ digits₂ ∧
        repunit base₁ digits₁ = N ∧ repunit base₂ digits₂ = N

/-- The only Goormaghtigh numbers are $31$ and $8191$. -/
def goormaghtigh_conjecture_statement : Prop :=
  ∀ (N : ℕ) (hN : IsGoormaghtighNumber N), N = 31 ∨ N = 8191

end FC.Goormaghtigh

section StatementCopy

-- Copy of further/statements/GoormaghtighEquation.lean of the repository (sha256 711aa18dcb173c847faad24428110535d0b44a26f1160ef2319b9d1bba8dfe49), without its import line.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Goormaghtigh's equation, effectively: there is one explicit
`T = goormaghtighMax integerConstant (factorialRange_6 arithmeticInProof_131)` such that every solution of
`(x^m - 1)/(x - 1) = (y^n - 1)/(y - 1)` in naturals with `2 ≤ x < y` and `3 ≤ n < m` (stated as
`∑_{i<m} x^i = ∑_{i<n} y^i`) has `x, y, m, n ≤ T`. This is effective finiteness, not a classification of
the solutions.
Proved in the source as `Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.goormaghtigh_bounded` (project 05). -/

namespace GoormaghtighEquation

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)

def abcStatementTower_4 (q t : ℕ) : ℕ := tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

def arithmeticExplicitInequalities_5 (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

def explicitInequalities_11 : ℕ → ℕ → ℕ := arithmeticExplicitInequalities_5 abcStatementTower_4

def arithmeticInProof_131 (e H n : ℕ) : ℕ := (H + 2) ^ explicitInequalities_11 e n

noncomputable section

open Polynomial

def factorialInProof_39 (e H : ℕ) : ℕ := (2 * e).factorial * (H + 1) ^ (2 * e + 1)

def factorialRange_6 (K : ℕ → ℕ → ℕ → ℕ) (e H : ℕ) : ℕ :=
  ((e + 1) * (2 ^ e * (e + 1) * H)) ^ 2 * factorialInProof_39 e (2 ^ e * (e + 1) * H) ^ 4 *
    (∑ a ∈ Finset.range (e + 1), K a (2 ^ e * (e + 1) * H) 3) ^ 4

def IsGoormaghtighSolution (x y m n : ℕ) : Prop :=
  2 ≤ x ∧ x < y ∧ 3 ≤ n ∧ n < m ∧ ∑ i ∈ Finset.range m, x ^ i = ∑ i ∈ Finset.range n, y ^ i

def corollariesInProof_419 (P : ℕ) : ℕ :=
  (2 ^ 22 * (P + 1) ^ (85 + P)) ^ (85 + P) + 2 ^ 22 * (P + 1) ^ (85 + P) + (85 + P)

def corollariesInProof_459 (M : ℕ) : ℕ :=
  4 * (M ^ 2 * 1024 ^ 21) ^ (M ^ 2 * 1024 ^ 21 + 105) + (M ^ 2 * 1024 ^ 21 + 105)

def maxInProof_66 (K : ℕ → ℕ) : ℕ :=
  max (corollariesInProof_419 ((K 19 ^ 20 + 1) * 2 ^ 42)) (corollariesInProof_459 (K 19 ^ 20 + 1))

def GoormaghtighBound (T : ℕ) : Prop :=
  ∀ x y m n : ℕ, IsGoormaghtighSolution x y m n → x ≤ T ∧ y ≤ T ∧ m ≤ T ∧ n ≤ T

def goormaghtighMax (K : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : ℕ :=
  max (maxInProof_66 K) (1 + B 3 4 + B 3 4 ^ 2 + B 3 4 ^ 3 + 5)

end

def Statement : Prop :=
  GoormaghtighBound (goormaghtighMax integerConstant (factorialRange_6 arithmeticInProof_131))

end GoormaghtighEquation

end StatementCopy

namespace GoormaghtighBridge

open GoormaghtighEquation FC.Goormaghtigh

theorem repunit_le_of_le_digits (b : ℕ) {d d' : ℕ} (h : d ≤ d') : repunit b d ≤ repunit b d' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

theorem repunit_le_of_le_base {b b' : ℕ} (d : ℕ) (h : b ≤ b') : repunit b d ≤ repunit b' d :=
  Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left h i

theorem repunit_lt_of_lt_base {b b' d : ℕ} (h : b < b') (hd : 2 ≤ d) : repunit b d < repunit b' d :=
  Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left h.le i)
    ⟨1, Finset.mem_range.2 (by omega), by simpa using h⟩

/-- In two repunit representations of the same number, the smaller base has the larger number of
digits (when the larger base's representation has at least two digits). -/
theorem digits_lt {b₁ b₂ d₁ d₂ : ℕ} (hb : b₁ < b₂) (hd : 2 ≤ d₂)
    (h : repunit b₁ d₁ = repunit b₂ d₂) : d₂ < d₁ := by
  by_contra hle
  push Not at hle
  have := lt_of_le_of_lt (repunit_le_of_le_digits b₁ hle) (repunit_lt_of_lt_base hb hd)
  omega

/-- An ordered pair of representations (`b₁ < b₂`) of a Goormaghtigh number gives a bounded number. -/
theorem le_of_lt_base {T b₁ b₂ d₁ d₂ N : ℕ} (hT : GoormaghtighBound T) (hb₁ : 2 ≤ b₁)
    (hb : b₁ < b₂) (hd₂ : 3 ≤ d₂) (h₁ : repunit b₁ d₁ = N) (h₂ : repunit b₂ d₂ = N) :
    N ≤ repunit T T := by
  have hd : d₂ < d₁ := digits_lt hb (by omega) (h₁.trans h₂.symm)
  have hsol : IsGoormaghtighSolution b₁ b₂ d₁ d₂ :=
    ⟨hb₁, hb, hd₂, hd, (h₁.trans h₂.symm : repunit b₁ d₁ = repunit b₂ d₂)⟩
  obtain ⟨-, hy, -, hn⟩ := hT b₁ b₂ d₁ d₂ hsol
  rw [← h₂]
  exact (repunit_le_of_le_digits b₂ hn).trans (repunit_le_of_le_base T hy)

/-- `GoormaghtighBound T` bounds every Goormaghtigh number by `repunit T T`. -/
theorem le_of_goormaghtighBound {T : ℕ} (hT : GoormaghtighBound T) (N : ℕ)
    (hN : IsGoormaghtighNumber N) : N ≤ repunit T T := by
  obtain ⟨b₁, b₂, d₁, d₂, hb₁, hb₂, hne, hd₁, hd₂, h₁, h₂⟩ := hN
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact le_of_lt_base hT hb₁ hlt hd₂ h₁ h₂
  · exact le_of_lt_base hT hb₂ hlt hd₁ h₂ h₁

/-- The statement bounds every Goormaghtigh number (in the sense of Formal Conjectures) by
`repunit T T`, with `T` the source's explicit constant. -/
theorem fc_goormaghtigh_le_of_alpoge (h : GoormaghtighEquation.Statement) (N : ℕ)
    (hN : IsGoormaghtighNumber N) :
    N ≤ repunit (goormaghtighMax integerConstant (factorialRange_6 arithmeticInProof_131))
      (goormaghtighMax integerConstant (factorialRange_6 arithmeticInProof_131)) :=
  le_of_goormaghtighBound h N hN

/-- Equivalently: the set of Goormaghtigh numbers is finite. -/
theorem fc_goormaghtigh_finite_of_alpoge (h : GoormaghtighEquation.Statement) :
    {N : ℕ | IsGoormaghtighNumber N}.Finite :=
  (Set.finite_Iic _).subset fun N hN => fc_goormaghtigh_le_of_alpoge h N hN

end GoormaghtighBridge

#print axioms GoormaghtighBridge.fc_goormaghtigh_le_of_alpoge
#print axioms GoormaghtighBridge.fc_goormaghtigh_finite_of_alpoge
