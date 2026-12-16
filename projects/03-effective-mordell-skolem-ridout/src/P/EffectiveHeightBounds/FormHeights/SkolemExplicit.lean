import P.EffectiveHeightBounds.FormHeights.ExplicitConstantsForm
import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth4
import P.EffectiveHeightBounds.SkolemAndPositivity.ArithmeticRoth4

namespace Arithmetic.Roth.Subspace
open Arithmetic.E

def skolemExplicit (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

namespace ExplicitConstantsFormImpl

theorem rangeLeAdd_11 {f : ℕ → ℕ} {m c : ℕ} (h : ∀ i ≤ m, f i ≤ c) :
    ∑ i ∈ Finset.range (m + 1), f i ≤ (m + 1) * c := by
  have := Finset.sum_le_card_nsmul (Finset.range (m + 1)) f c fun i hi =>
    h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  simpa using this

theorem powBoundInProof_352 {a b m n : ℕ} (hab : a ≤ b) (hmn : m ≤ n) (hb : 0 < b) :
    a ^ m ≤ b ^ n :=
  (Nat.pow_le_pow_left hab m).trans (Nat.pow_le_pow_right hb hmn)

theorem powPos_24 (N : ℕ) : 0 < N ^ N := by
  rcases N.eq_zero_or_pos with rfl | h
  · simp
  · exact pow_pos h N

theorem powBoundInProof_964 {N' N : ℕ} (h : N' ≤ N) : N' ^ N' ≤ N ^ N := by
  rcases N'.eq_zero_or_pos with rfl | h'
  · rw [pow_zero]
    exact Nat.succ_le_of_lt (powPos_24 N)
  · exact powBoundInProof_352 h h (h'.trans_le h)

theorem unfoldPowLePowRightLe_3 {n e d n' e' d' : ℕ} (hn : n ≤ n') (he : e ≤ e') (hd : d ≤ d') :
    abcStatementTower_3 n e d ≤ abcStatementTower_3 n' e' d' := by
  unfold abcStatementTower_3
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (LamIdentityAbcStatementCondition.monotoneTower 4 (by omega)))

theorem skolemPeriodBound {N' N : ℕ} (h : N' ≤ N) : skolemPeriod N' ≤ skolemPeriod N := by
  unfold skolemPeriod torsionBound
  exact Nat.factorial_le (powBoundInProof_352 (Nat.mul_le_mul_left 2 (Nat.factorial_le h))
    (Nat.add_le_add_right (Nat.factorial_le h) 1) (Nat.mul_pos two_pos (Nat.factorial_pos N)))

theorem factorialBound_43 {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    factorialInProof_57 N' M ≤ factorialInProof_57 N M := by
  unfold factorialInProof_57
  exact Nat.mul_le_mul (Nat.factorial_le h) (powBoundInProof_352
    (Nat.mul_le_mul (powBoundInProof_964 h) (Nat.pow_le_pow_right (Nat.succ_pos M) h)) h
    (Nat.mul_pos (powPos_24 N) (pow_pos (Nat.succ_pos M) N)))

theorem unfoldSkolemPeriodLe {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    skolemPeriodFactorial N' M ≤ skolemPeriodFactorial N M := by
  unfold skolemPeriodFactorial arithmeticRoth_31
  have hL := skolemPeriodBound h
  have hL0Impl : 0 < 2 * skolemPeriod N := Nat.mul_pos two_pos (Nat.factorial_pos _)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h 2)
    (Nat.pow_le_pow_right (Nat.succ_pos M) hL))
    (powBoundInProof_352 (Nat.mul_le_mul_left 2 hL) h hL0Impl)) (factorialBound_43 M h)

theorem rangeFactorialLeFactorial_2 {N' N : ℕ} (h : N' ≤ N) :
    rangeFactorial_12 abcStatementTower_3 N' ≤ (N + 1) * ((N.factorial + 1) * abcStatementTower_3 N N N.factorial) := by
  unfold rangeFactorial_12
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), abcStatementTower_3 n N' d
      ≤ (N' + 1) * ((N'.factorial + 1) * abcStatementTower_3 N N N.factorial) :=
        rangeLeAdd_11 fun n hn => rangeLeAdd_11 fun d hd =>
          unfoldPowLePowRightLe_3 (hn.trans h) h (hd.trans hF)
    _ ≤ (N + 1) * ((N.factorial + 1) * abcStatementTower_3 N N N.factorial) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem rangeFactorialLeFactorial {N' N : ℕ} (h : N' ≤ N) :
    rangeFactorial_13 arithmeticAbelianHeights_16 N' ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) := by
  unfold rangeFactorial_13
  have hF := Nat.factorial_le h
  calc ∑ n ∈ Finset.range (N' + 1), ∑ d ∈ Finset.range (N'.factorial + 1), arithmeticAbelianHeights_16 n d
      ≤ (N' + 1) * ((N'.factorial + 1) * (2 * N.factorial ^ 3)) :=
        rangeLeAdd_11 fun n _ => rangeLeAdd_11 fun d hd =>
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hd.trans hF) 3)
    _ ≤ (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem factorialBound_68 {N' N : ℕ} (M : ℕ) (h : N' ≤ N) :
    rangeFactorialSkolemPeriod abcStatementTower_3 arithmeticAbelianHeights_16 N' M ≤
      (N + 1) * ((N.factorial + 1) * abcStatementTower_3 N N N.factorial) *
        (1 + skolemPeriod N * (M + 1) + N * skolemPeriodFactorial N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        skolemPeriodFactorial N M + 1 := by
  unfold rangeFactorialSkolemPeriod
  have h1 := rangeFactorialLeFactorial_2 h
  have h2 := rangeFactorialLeFactorial h
  have h3 := skolemPeriodBound h
  have h4 := unfoldSkolemPeriodLe M h
  gcongr

theorem skolemPeriodLeSkolemExplicit (N M : ℕ) :
    skolemPeriodInProof abcStatementTower_3 arithmeticAbelianHeights_16 N M ≤ skolemExplicit N M := by
  have hs : rangeSkolemPeriod abcStatementTower_3 arithmeticAbelianHeights_16 N M ≤
      (N + 1) * (skolemPeriod N * ((N + 1) * ((N.factorial + 1) * abcStatementTower_3 N N N.factorial) *
        (1 + skolemPeriod N * (M + 1) + N * skolemPeriodFactorial N M +
          (N + 1) * ((N.factorial + 1) * (2 * N.factorial ^ 3)) * (M + 2)) +
        skolemPeriodFactorial N M + 1 + 1)) + N := by
    unfold rangeSkolemPeriod
    exact Nat.add_le_add_right (rangeLeAdd_11 fun N' hN' =>
      Nat.mul_le_mul (skolemPeriodBound hN') (Nat.add_le_add_right (factorialBound_68 M hN') 1)) N
  unfold skolemPeriodInProof
  exact Nat.add_le_add_right hs _

end ExplicitConstantsFormImpl

theorem skolemBound_explicit : SkolemBound skolemExplicit := fun N M c u0 hc hu hz => by
  obtain ⟨k, hk, h⟩ := hRootHcardCard abcStatementTower_3 arithmeticAbelianHeights_16 blockSizeExplicitConstantsForm primrecNatMul
    N M c u0 hc hu hz
  exact ⟨k, hk.trans (ExplicitConstantsFormImpl.skolemPeriodLeSkolemExplicit N M), h⟩

end Arithmetic.Roth.Subspace
