import Mathlib

/-!
# Bridge: the further theorem `BuchiProblem.Statement` implies the Formal Conjectures statement of Büchi's problem

* `FC.Buchi`: copies of `Buchi.IsBuchi` and of the statement of `Buchi.buchi_problem` from
  FormalConjectures/Wikipedia/Buchi.lean (Formal Conjectures commit dafc97c4), the sorry'd theorem turned
  into a `def … : Prop` (`buchi_problem_statement`). No adjustment was needed.
* `BuchiProblem`: the standalone statement of
  `Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.buchi_integerSquares` (project 05), copied
  from further/statements/BuchiProblem.lean (the copy carries the file's sha256).

The bridge uses only that `BuchiBound M₀` holds for some `M₀`: with `M = max M₀ 2`, if `(x + n)² + a`
is a square `y n ^ 2` for every `n < M`, then `y` has constant second difference of squares `2`, so
`y i ^ 2 = (i + c) ^ 2`; comparing `i = 0` and `i = 1` gives `x = c` and `a = 0`.
-/

namespace FC.Buchi

/-- `IsBuchi M` asserts that whenever `M` consecutive values `(x + n)² + a` (for
`n = 0, …, M - 1`) are all perfect squares, then `a` must be `0`. -/
def IsBuchi (M : ℕ) : Prop :=
  ∀ x a : ℤ, (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → a = 0

/--
**Büchi's problem**
There exists a positive integer $M$ such that, for all integers $x$ and $a$,
if $(x+n)^2 + a$ is a square for $M$ consecutive values of $n$, then $a = 0$.
-/
def buchi_problem_statement : Prop :=
    ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M

end FC.Buchi

section StatementCopy

-- Copy of further/statements/BuchiProblem.lean of the repository (sha256 1e7cd54e37d74a727f297fb1ed625243c4b07ef7bc7d9d9aac8e5d46e6d0ac23), without its import line.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Büchi's problem over ℤ with an explicit length: for every M ≥ M(2) and every x : ℕ → ℤ with
x(i+2)² − 2x(i+1)² + x(i)² = 2 whenever i + 2 < M, there is c ∈ ℤ with x(i)² = (i + c)² for all i < M; here
M = valueRunBound polyValueAbcConstant is an explicit tower-type function
(M(r) = G^[99^5](r), G(b) = (b+2)^(b+2) + (b+1)·Σ_{e,H,d,n ≤ b} polyValueAbcConstant e H d n).
Proved in the source as `Arithmetic.AckermannBounds.SquareValuesAndRationalDistances.buchi_integerSquares` (project 05). -/

noncomputable section

namespace BuchiProblem

open Polynomial

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def sharpConstant (d n : ℕ) : ℕ := tower (100 * (d + 1)) (d + n)

def corollariesInProof_165 (e H : ℕ) : ℕ := (2 * H * H + 1) ^ (e * e)

def arithmeticAbelianHeights_7 (e H : ℕ) : ℕ := (2 * e + 1) ^ (2 * e + 1) * (H + 1) ^ (2 * e)

def corollariesInProof_54 (e H : ℕ) : ℕ :=
  (2 * (e + 1)) ^ 2 * (H * H) + (4 * (e + 1)) ^ 2 * (arithmeticAbelianHeights_7 e (H * H) * 2) ^ 4 + 1

def corollariesInProof_176 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H

def corollariesInProof_96 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H ^ 3

def corollariesInProof_250 (e H : ℕ) : ℕ := e * (corollariesInProof_165 e H + 1)

def corollariesInProof_254 (e H : ℕ) : ℕ := 2 * (((corollariesInProof_165 e H + 1) * (2 * H) ^ corollariesInProof_165 e H) ^ e) ^ 2

def corollariesInProof_91 (e H n : ℕ) : ℕ := (n + 1) * (corollariesInProof_250 e H + 1)

def corollariesInProof_36 (e H _n : ℕ) : ℕ :=
  (e + 2) * corollariesInProof_54 (corollariesInProof_250 e H) (corollariesInProof_254 e H) + corollariesInProof_254 e H * (H * corollariesInProof_96 e H) ^ e + 1

def factorialInProof_8 (e H : ℕ) : ℕ := corollariesInProof_54 e (corollariesInProof_96 e H + 1) * (e + 2) + 1

def corollariesInProof_102 (e H : ℕ) : ℕ :=
  e * corollariesInProof_54 e (e * H) + e * corollariesInProof_54 e H +
    (e + 1) * H * ((e + 1) * H + 1) ^ e + 1

def corollariesInProof_115 (e H : ℕ) : ℕ :=
  e * H * H + 2 ^ (e * e) * (e * e + 1) * ((e + 1) * H * ((e + 1) * H + 1) ^ e)

def corollariesInProof_155 (e H : ℕ) : ℕ := (2 * ((e + 1) ^ 2 * (H + 1)) ^ 2) ^ e

def corollariesInProof_325 (e H : ℕ) : ℕ := (e + 1) * corollariesInProof_176 e H ^ (e + 1) + corollariesInProof_176 e H ^ e

def corollariesInProof_191 (e H : ℕ) : ℕ :=
  (e + 2) * 2 * (2 * corollariesInProof_325 e H + 1) ^ e * corollariesInProof_155 e (corollariesInProof_176 e H) + 1

def corollariesInProof_291 (e H : ℕ) : ℕ := corollariesInProof_176 e H + corollariesInProof_176 (2 * e + 1) (corollariesInProof_191 e H)

def corollariesInProof_95 (e : ℕ) : ℕ := (2 * e + 1) * (2 * e + 1)

def corollariesInProof_100 (e H : ℕ) : ℕ := H + corollariesInProof_176 e H + corollariesInProof_115 (2 * e + 1) (corollariesInProof_291 e H)

def descendedBlowupData (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (corollariesInProof_95 s.1, corollariesInProof_100 s.1 s.2.1, s.1 * (s.2.2 + 1))

def maxDescendedBlowupData_2 : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => corollariesInProof_91 s.1 s.2.1 s.2.2
  | k + 1, s => max (corollariesInProof_91 s.1 s.2.1 s.2.2) (maxDescendedBlowupData_2 k (descendedBlowupData s))

def maxDescendedBlowupData : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => corollariesInProof_36 s.1 s.2.1 s.2.2
  | k + 1, s => max (corollariesInProof_36 s.1 s.2.1 s.2.2)
      (maxDescendedBlowupData k (descendedBlowupData s) + corollariesInProof_102 (corollariesInProof_95 s.1) (corollariesInProof_100 s.1 s.2.1) +
        factorialInProof_8 (corollariesInProof_95 s.1) (corollariesInProof_100 s.1 s.2.1 + s.2.1))

def corollariesInProof_24 (e H n : ℕ) : ℕ := maxDescendedBlowupData_2 e (e, H + 1, n)

def corollariesInProof_27 (e H n : ℕ) : ℕ := maxDescendedBlowupData e (e, H + 1, n)

def corollariesInProof_76 (D C : ℕ → ℕ → ℕ → ℕ) (C' : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := C' d (D e H n) + C e H n

def boxSumStep (A : ℕ → ℕ → ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) + (b + 1) * ∑ e ∈ Finset.range (b + 1), ∑ H ∈ Finset.range (b + 1),
    ∑ d ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (b + 1), A e H d n

def iterate99Pow (G : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := G^[99 ^ k]

def valueRunBound (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := iterate99Pow (boxSumStep C) 5

def polyValueAbcConstant : ℕ → ℕ → ℕ → ℕ → ℕ := corollariesInProof_76 corollariesInProof_24 corollariesInProof_27 sharpConstant

def BuchiBound (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def Statement : Prop := BuchiBound (valueRunBound polyValueAbcConstant 2)

end BuchiProblem
end -- noncomputable section (left open at the end of the statement file)

end StatementCopy

namespace BuchiBridge

open BuchiProblem

/-- `BuchiBound M₀` for any `M₀` gives `IsBuchi (max M₀ 2)`. -/
theorem isBuchi_of_buchiBound {M₀ : ℕ} (h : BuchiBound M₀) : FC.Buchi.IsBuchi (max M₀ 2) := by
  intro x a hsq
  set M := max M₀ 2 with hM
  have hsq' : ∀ n : ℕ, n < M → ∃ y : ℤ, (x + (n : ℤ)) ^ 2 + a = y * y := fun n hn =>
    hsq n (Finset.mem_range.2 hn)
  choose! u hu' using hsq'
  have hu : ∀ i, i < M → (x + (i : ℤ)) ^ 2 + a = u i ^ 2 := fun i hi => by
    rw [hu' i hi]; ring
  have hrec : ∀ i : ℕ, i + 2 < M → u (i + 2) ^ 2 - 2 * u (i + 1) ^ 2 + u i ^ 2 = 2 := by
    intro i hi
    rw [← hu (i + 2) hi, ← hu (i + 1) (by omega), ← hu i (by omega)]
    push_cast; ring
  obtain ⟨c, hc⟩ := h M (le_max_left _ _) u hrec
  have h0 := hc 0 (by omega)
  have h1 := hc 1 (by omega)
  rw [← hu 0 (by omega)] at h0
  rw [← hu 1 (by omega)] at h1
  push_cast at h0 h1
  have hxc : x = c := by nlinarith
  subst hxc
  nlinarith

/-- The statement implies `Buchi.buchi_problem`. -/
theorem fc_buchi_problem_of_alpoge (h : BuchiProblem.Statement) :
    FC.Buchi.buchi_problem_statement :=
  ⟨max (valueRunBound polyValueAbcConstant 2) 2, le_trans (by norm_num) (le_max_right _ _),
    isBuchi_of_buchiBound h⟩

end BuchiBridge

#print FC.Buchi.buchi_problem_statement
#print axioms BuchiBridge.fc_buchi_problem_of_alpoge
