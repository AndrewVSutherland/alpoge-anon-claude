import P.AbcPolynomialMethod.Specialization.ArithmeticCondition

section

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps

private lemma mulLePow_11 (n : ℕ) : 2 * (n + 7) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (n + 6) := Nat.one_le_two_pow
    omega

private lemma mulLePow_38 {c E : ℕ} (hc : 2 ≤ c) (hE : 7 ≤ E) : 2 * c * E ≤ c ^ E := by
  obtain ⟨n, rfl⟩ : ∃ n, E = n + 7 := ⟨E - 7, by omega⟩
  have h1 : 2 ^ (n + 6) ≤ c ^ (n + 6) := Nat.pow_le_pow_left hc _
  have h2 := mulLePow_11 n
  calc 2 * c * (n + 7) = c * (2 * (n + 7)) := by ring
    _ ≤ c * c ^ (n + 6) := Nat.mul_le_mul_left _ (h2.trans h1)
    _ = c ^ (n + 7) := by ring

private lemma sizeBound_6 {y c m E : ℕ} (hy : 2 ≤ y) (hc : 2 ≤ c) (hm : m ≤ c) (hE : 7 ≤ E) :
    (y ^ m * c) ^ E ≤ y ^ c ^ E := by
  have hy1 : 1 ≤ y := by omega
  have hcyImpl : c ≤ y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)
  calc (y ^ m * c) ^ E = y ^ (m * E) * c ^ E := by rw [mul_pow, pow_mul]
    _ ≤ y ^ (c * E) * (y ^ c) ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hy1 (Nat.mul_le_mul_right _ hm))
          (Nat.pow_le_pow_left hcyImpl E)
    _ = y ^ (2 * c * E) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ y ^ c ^ E := Nat.pow_le_pow_right hy1 (mulLePow_38 hc hE)

private lemma monotoneInProof_19 (a : ℕ) : Monotone (arithmeticInProof a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma powBoundInProof_438 (a : ℕ) : 7 ≤ (a + 10) ^ 2 :=
  (by norm_num : 7 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)

private lemma oneLePow_13 (a i b : ℕ) : 1 ≤ (arithmeticInProof a)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact Nat.one_le_pow _ _ (by omega)

private lemma addLePow_45 (a b Q : ℕ) : arithmeticInProof a (b + Q) ≤ (Q + 2) ^ arithmeticInProof a b := by
  unfold arithmeticInProof
  have hle : a + (b + Q) + 2 ≤ (Q + 2) ^ 1 * (a + b + 2) := by rw [pow_one]; nlinarith
  exact (Nat.pow_le_pow_left hle _).trans
    (sizeBound_6 (by omega) (by omega) (by omega) (powBoundInProof_438 a))

private lemma powBoundInProof_372 (a : ℕ) {x y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) (hx : x ≤ y ^ M) :
    arithmeticInProof a x ≤ y ^ arithmeticInProof a M := by
  have toExtInProof_19 : 2 ≤ y ^ M := hy.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hM)
  have hle : a + y ^ M + 2 ≤ y ^ M * (a + M + 2) := by nlinarith
  calc arithmeticInProof a x ≤ arithmeticInProof a (y ^ M) := monotoneInProof_19 a hx
    _ = (a + y ^ M + 2) ^ (a + 10) ^ 2 := rfl
    _ ≤ (y ^ M * (a + M + 2)) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left hle _
    _ ≤ y ^ arithmeticInProof a M := sizeBound_6 hy (by omega) (by omega) (powBoundInProof_438 a)

theorem succIterateSuccApply : ArithmeticCondition_16 := by
  intro a i b Q
  induction i with
  | zero => simpa using addLePow_45 a b Q
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (arithmeticInProof a) (i + 1) b]
    exact powBoundInProof_372 a (by omega) (oneLePow_13 a i b) ih

end ExplicitBounds.NumberFieldAbc.GrowthSteps
