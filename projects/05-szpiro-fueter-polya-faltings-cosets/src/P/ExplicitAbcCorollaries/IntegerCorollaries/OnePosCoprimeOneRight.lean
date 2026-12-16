module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ArithmeticConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement

namespace NaturalInequalityAtCondition_5

theorem naturalRadicalLeY {m : ℕ} (hm : m ≠ 0) : naturalRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

theorem naturalRadicalBound_2 {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : naturalRadical m ≤ naturalRadical n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)

theorem naturalRadicalIdentity_2 (m : ℕ) {k : ℕ} (hk : k ≠ 0) : naturalRadical (m ^ k) = naturalRadical m := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow m hk]

theorem naturalRadicalLeMul_4 {n a b c d : ℕ} (hn : 0 < n) (ha : n = a ^ 2 * b ^ 3)
    (hc : n + 1 = c ^ 2 * d ^ 3) : naturalRadical (n * 1 * (n + 1)) ≤ a * b * c * d := by
  have hNeInProof : a * b * c * d ≠ 0 := by
    have h1 : a ^ 2 * b ^ 3 ≠ 0 := by omega
    have h2 : c ^ 2 * d ^ 3 ≠ 0 := by omega
    simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at h1 h2 ⊢
    exact ⟨⟨⟨h1.1, h1.2⟩, h2.1⟩, h2.2⟩
  have hdvd : n * 1 * (n + 1) ∣ (a * b * c * d) ^ 3 := by
    rw [mul_one, hc, ha]
    exact ⟨a * c, by ring⟩
  calc naturalRadical (n * 1 * (n + 1)) ≤ naturalRadical ((a * b * c * d) ^ 3) :=
        naturalRadicalBound_2 hdvd (pow_ne_zero 3 hNeInProof)
    _ = naturalRadical (a * b * c * d) := naturalRadicalIdentity_2 _ (by norm_num)
    _ ≤ a * b * c * d := naturalRadicalLeY hNeInProof

end NaturalInequalityAtCondition_5

open NaturalInequalityAtCondition_5 in
theorem onePosCoprimeOneRight : NaturalInequalityAtCondition_5 := by
  intro ε K hε hK n a b c d hn ha hc
  have habc := hK n 1 (n + 1) hn one_pos (Nat.coprime_one_right n) rfl
  have hradImpl := naturalRadicalLeMul_4 hn ha hc
  have hPowEqBy_678 : (a * b * c * d) ^ 2 * (b * d) ≤ (n + 1) ^ 2 := by
    have : (a * b * c * d) ^ 2 * (b * d) = n * (n + 1) := by rw [ha] at hc ⊢; rw [hc]; ring
    rw [this, sq]
    exact Nat.mul_le_mul_right _ (Nat.le_succ n)
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hXIdentity_2
  set B : ℝ := ((b * d : ℕ) : ℝ) with hBdefImpl
  set P : ℝ := ((a * b * c * d : ℕ) : ℝ) with hPdef
  set R : ℝ := ((naturalRadical (n * 1 * (n + 1)) : ℕ) : ℝ) with hSubmoduleConditionEqMaxSubmodule
  have hN : 0 < N := by positivity
  have hB : 0 ≤ B := by positivity
  have hP : 0 ≤ P := by positivity
  have hR : 0 ≤ R := by positivity
  have hSubMemPow : 0 ≤ 1 + ε := by linarith
  have ht : 0 ≤ (1 + ε) / 2 := by linarith
  have hPowNeZeroIdentity : N ≤ K * R ^ (1 + ε) := by simpa [hXIdentity_2, hSubmoduleConditionEqMaxSubmodule] using habc
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    have : K * R ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.rpow_nonneg hR _)
    linarith
  have hRP : R ^ (1 + ε) ≤ P ^ (1 + ε) :=
    Real.rpow_le_rpow hR (by simp only [hSubmoduleConditionEqMaxSubmodule, hPdef]; exact_mod_cast hradImpl) hSubMemPow
  have hprodImpl : P ^ 2 * B ≤ N ^ 2 := by
    simp only [hPdef, hBdefImpl, hXIdentity_2]; exact_mod_cast hPowEqBy_678
  have hpowImpl : (P ^ 2 * B) ^ ((1 + ε) / 2) ≤ (N ^ 2) ^ ((1 + ε) / 2) :=
    Real.rpow_le_rpow (by positivity) hprodImpl ht
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((1 + ε) / 2) = x ^ (1 + ε) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by positivity) hB, hsq P hP, hsq N hN.le,
    Real.rpow_add hN, Real.rpow_one] at hpowImpl
  have key : N * B ^ ((1 + ε) / 2) ≤ N * (K * N ^ ε) := by
    calc N * B ^ ((1 + ε) / 2) ≤ K * R ^ (1 + ε) * B ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right hPowNeZeroIdentity (Real.rpow_nonneg hB _)
      _ ≤ K * P ^ (1 + ε) * B ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRP hK0)
            (Real.rpow_nonneg hB _)
      _ = K * (P ^ (1 + ε) * B ^ ((1 + ε) / 2)) := by ring
      _ ≤ K * (N * N ^ ε) := mul_le_mul_of_nonneg_left hpowImpl hK0
      _ = N * (K * N ^ ε) := by ring
  exact le_of_mul_le_mul_left key hN

end Arithmetic.IntegerAbcCorollaries
