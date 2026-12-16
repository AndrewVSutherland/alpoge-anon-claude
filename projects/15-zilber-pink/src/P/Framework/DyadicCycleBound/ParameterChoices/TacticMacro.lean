module
public import P.Framework.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LogImpl

def mvPolynomialInProof_6 (x n : ℕ) : Prop := x ≤ 2 ^ n
def idealMvPolynomial_2 (x n : ℕ) : Prop := 2 ^ n ≤ x
def LogCondition_8 (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem LogCondition_8.up (h : LogCondition_8 x n) : mvPolynomialInProof_6 x n := by
  exact h.le
theorem LogCondition_8.lo (h : LogCondition_8 x n) : idealMvPolynomial_2 x n := by
  exact h.ge

theorem xLeY (hx : mvPolynomialInProof_6 x n) (hy : idealMvPolynomial_2 y m) (h : n ≤ m) : x ≤ y := by
  exact hx.trans ((Nat.pow_le_pow_right two_pos h).trans hy)
theorem valuationLtOne_13 (hx : mvPolynomialInProof_6 x n) (hy : idealMvPolynomial_2 y m) (h : n < m) : x < y := by
  exact hx.trans_lt ((Nat.pow_lt_pow_right one_lt_two h).trans_le hy)
theorem mvPolynomialInProof_6.mono (hx : mvPolynomialInProof_6 x n) (h : n ≤ m) : mvPolynomialInProof_6 x m := by
  exact hx.trans (Nat.pow_le_pow_right two_pos h)
theorem idealMvPolynomial_2.mono (hx : idealMvPolynomial_2 x n) (h : m ≤ n) : idealMvPolynomial_2 x m := by
  exact (Nat.pow_le_pow_right two_pos h).trans hx
theorem mvPolynomialInProof_6.lamInProof_2 (hy : mvPolynomialInProof_6 y n) (h : x ≤ y) : mvPolynomialInProof_6 x n := by
  exact h.trans hy
theorem idealMvPolynomial_2.lamInProof_2 (hx : idealMvPolynomial_2 x n) (h : x ≤ y) : idealMvPolynomial_2 y n := by
  exact hx.trans h

theorem mvPolynomialInProof_6.aevalIff : mvPolynomialInProof_6 0 0 := by
  exact Nat.zero_le _
theorem mvPolynomialInProof_6.ackMembership : mvPolynomialInProof_6 1 0 := by
  exact le_rfl
theorem mvPolynomialInProof_6.starIdentity : mvPolynomialInProof_6 2 1 := by
  exact le_rfl
theorem mvPolynomialInProof_6.mvPolynomialOfNat (n : ℕ) : mvPolynomialInProof_6 (OfNat.ofNat n) (OfNat.ofNat n) := by
  exact (Nat.lt_two_pow_self).le
theorem mvPolynomialInProof_6.powLeExp_3 (n : ℕ) : mvPolynomialInProof_6 (2 ^ n) n := by
  exact le_rfl
theorem mvPolynomialInProof_6.add (hx : mvPolynomialInProof_6 x n) (hy : mvPolynomialInProof_6 y m) : mvPolynomialInProof_6 (x + y) (max n m + 1) := by
  have h1 := hx.mono (le_max_left n m)
  have h2 := hy.mono (le_max_right n m)
  unfold mvPolynomialInProof_6 at *
  rw [pow_succ]
  omega
theorem mvPolynomialInProof_6.mul (hx : mvPolynomialInProof_6 x n) (hy : mvPolynomialInProof_6 y m) : mvPolynomialInProof_6 (x * y) (n + m) := by
  rw [mvPolynomialInProof_6, pow_add]
  exact Nat.mul_le_mul hx hy
theorem mvPolynomialInProof_6.pow (hx : mvPolynomialInProof_6 x n) (k : ℕ) : mvPolynomialInProof_6 (x ^ k) (k * n) := by
  rw [mvPolynomialInProof_6, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem mvPolynomialInProof_6.evalLePow (hx : mvPolynomialInProof_6 x n) (hy : idealMvPolynomial_2 y m) : mvPolynomialInProof_6 (x / y) (n - m) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [mvPolynomialInProof_6]
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ = 2 ^ m * 2 ^ (n - m) := pow_add _ _ _
    _ ≤ y * 2 ^ (n - m) := Nat.mul_le_mul_right _ hy
theorem mvPolynomialInProof_6.logBound_7 (hx : mvPolynomialInProof_6 x n) : Nat.log 2 x ≤ n := by
  calc Nat.log 2 x ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hx
    _ = n := Nat.log_pow one_lt_two n
theorem mvPolynomialInProof_6.logLeNatAbs (hx : mvPolynomialInProof_6 x n) (hn : mvPolynomialInProof_6 (n + 1) m) : mvPolynomialInProof_6 (logLeNatAbs x) (3 * m) := by
  have h : Nat.log 2 x + 1 ≤ 2 ^ m := (Nat.succ_le_succ hx.logBound_7).trans hn
  rw [mvPolynomialInProof_6, ArithmeticProofFramework.DyadicCycleBound.logLeNatAbs, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h 3

theorem idealMvPolynomial_2.aIdentityTwoPowPos (h : 1 ≤ x) : idealMvPolynomial_2 x 0 := by
  exact h
theorem idealMvPolynomial_2.aIdentity (h : idealMvPolynomial_2 x n) : 1 ≤ x := by
  exact (Nat.one_le_two_pow).trans h
theorem idealMvPolynomial_2.powLeExp_3 (n : ℕ) : idealMvPolynomial_2 (2 ^ n) n := by
  exact le_rfl
theorem idealMvPolynomial_2.mul (hx : idealMvPolynomial_2 x n) (hy : idealMvPolynomial_2 y m) : idealMvPolynomial_2 (x * y) (n + m) := by
  rw [idealMvPolynomial_2, pow_add]
  exact Nat.mul_le_mul hx hy
theorem idealMvPolynomial_2.pow (hx : idealMvPolynomial_2 x n) (k : ℕ) : idealMvPolynomial_2 (x ^ k) (k * n) := by
  rw [idealMvPolynomial_2, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem idealMvPolynomial_2.evalLePow (hx : idealMvPolynomial_2 x n) (hy : mvPolynomialInProof_6 y m) (h0 : 0 < y) (h : m ≤ n) : idealMvPolynomial_2 (x / y) (n - m) := by
  rw [idealMvPolynomial_2, Nat.le_div_iff_mul_le h0]
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
    _ ≤ x := hx
theorem idealMvPolynomial_2.logLeNatAbs (x : ℕ) : idealMvPolynomial_2 (logLeNatAbs x) 0 := by
  exact Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem maxIdentity_28 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by
  omega
theorem maxIdentity_27 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by
  omega
theorem maxIdentity_29 (a b c : ℕ) : c * max a b = max (c * a) (c * b) := by
  exact Nat.mul_max_mul_left c a b |>.symm

macro "macroTactic" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply LogCondition_8.up; assumption) | exact mvPolynomialInProof_6.aevalIff | exact mvPolynomialInProof_6.ackMembership | exact mvPolynomialInProof_6.starIdentity | exact mvPolynomialInProof_6.mvPolynomialOfNat _
  | apply mvPolynomialInProof_6.add | apply mvPolynomialInProof_6.mul | exact mvPolynomialInProof_6.powLeExp_3 _ | apply mvPolynomialInProof_6.pow | (apply mvPolynomialInProof_6.evalLePow; on_goal 2 => assumption))
macro "macroTactic_2" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply LogCondition_8.lo; assumption) | apply idealMvPolynomial_2.mul | exact idealMvPolynomial_2.powLeExp_3 _ | apply idealMvPolynomial_2.pow)

end ArithmeticProofFramework.DyadicCycleBound.LogImpl
