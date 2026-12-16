import P.NumberFieldAbc.RelativeForm.Height

namespace Arithmetic.RelativeForm.NumberFieldFinrankCondition_24
open Arithmetic.One Arithmetic.V.GrowthSteps

theorem unfoldFactorialLe (d : ℕ) : 6 ≤ factorialInProof_3 d := by
  unfold factorialInProof_3
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)

theorem powBoundInProof_191 (d : ℕ) : 16 * d ^ 2 ≤ factorialInProof_3 d := by
  unfold factorialInProof_3
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring

private lemma powBoundInProof_334 (d : ℕ) : factorialInProof_3 d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold factorialInProof_3
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]

private lemma powBoundInProof_297 (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have h8Impl : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have expInProof_148 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at h8Impl; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma maxLePow_14 (d L : ℕ) :
    max (2 ^ 2 ^ L) (factorialInProof_3 d) ≤ 2 ^ (2 ^ L + 6 * ((d + 3) * (d + 3))) ∧
      2 ^ L + 6 * ((d + 3) * (d + 3)) + 7 ≤ 2 ^ (L + 8 * (d + 3)) := by
  refine ⟨max_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)) ?_, ?_⟩
  · exact (powBoundInProof_334 d).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  · have := powBoundInProof_297 d L
    omega

theorem addBound_61 (d n L : ℕ) :
    10 ^ 12 * (L + 8 * (d + 3) + 1) ≤ factorialInProof_18 d n L ∧ 4 * (n + 2) * factorialInProof_3 d ≤
        factorialInProof_18 d n L := by
  have hC := unfoldFactorialLe d
  unfold factorialInProof_18 arithmeticOne_2
  have hA : factorialInProof_3 d ≤ (factorialInProof_3 d ^ 3 + 1) ^ 3 :=
    calc factorialInProof_3 d ≤ factorialInProof_3 d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ factorialInProof_3 d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (factorialInProof_3 d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (factorialInProof_3 d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc 10 ^ 12 * (L + 8 * (d + 3) + 1) = 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by ring
      _ ≤ 10 ^ 12 * (factorialInProof_3 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) :=    by
        gcongr; omega
  · calc 4 * (n + 2) * factorialInProof_3 d ≤ 10 ^ 12 * factorialInProof_3 d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * factorialInProof_3 d)]
      _ ≤ 10 ^ 12 * (factorialInProof_3 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega

theorem maxLePow_6 (d L : ℕ) :
    2 * max (2 ^ 2 ^ L) (factorialInProof_3 d) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  obtain ⟨hg, hB⟩ := maxLePow_14 d L
  generalize max (2 ^ 2 ^ L) (factorialInProof_3 d) = g at hg
  generalize 2 ^ L + 6 * ((d + 3) * (d + 3)) = B at hg hB
  have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have h2 : 2 ^ (B + 2) = 2 ^ B * 4 := by rw [pow_add]; norm_num
  calc 2 * g + 1 ≤ 2 ^ (B + 2) := by omega
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem maxLePow_8 (bGt : MonotoneConditionCondition) (d n L : ℕ) :
    existsLogCard d 3 (max (2 ^ 2 ^ L) (factorialInProof_3 d)) ≤ 2 ^ 2 ^ factorialInProof_18 d n L := by
  have hlev : existsLogCard d 3 (max (2 ^ 2 ^ L) (factorialInProof_3 d)) =
      (arithmeticInProof d)^[9 ^ 3] (max (2 ^ 2 ^ L) (factorialInProof_3 d)) := rfl
  have hitImpl := (bGt d).2.1 (9 ^ 3) (max (2 ^ 2 ^ L) (factorialInProof_3 d))
  rw [← hlev] at hitImpl
  have hS := (addBound_61 d n L).1
  obtain ⟨hg, hB⟩ := maxLePow_14 d L
  have hdB : d + 2 ≤ 2 ^ L + 6 * ((d + 3) * (d + 3)) := by
    have : d + 2 ≤ 6 * ((d + 3) * (d + 3)) := by nlinarith
    exact le_trans this (Nat.le_add_left _ _)
  generalize existsLogCard d 3 (max (2 ^ 2 ^ L) (factorialInProof_3 d)) = v at hitImpl ⊢
  generalize max (2 ^ 2 ^ L) (factorialInProof_3 d) = g at hg hitImpl
  generalize 2 ^ L + 6 * ((d + 3) * (d + 3)) = B at hg hB hdB
  generalize factorialInProof_18 d n L = T at hS ⊢
  generalize hk : 2 * 9 ^ 3 = k at hitImpl
  have hk' : k = 1458 := by rw [← hk]; norm_num
  have hNatDegreeIdentity_8 : B < 2 ^ B := Nat.lt_two_pow_self
  have hbase : d + g + 2 ≤ 2 ^ (B + 1) := by
    have : 2 ^ (B + 1) = 2 ^ B * 2 := pow_succ _ _
    omega
  have hE : (d + 11) ^ k ≤ 2 ^ ((d + 11) * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hB1 : B + 1 ≤ 2 ^ (L + 8 * (d + 3)) := by omega
  have hkT : L + 8 * (d + 3) + (d + 11) * k ≤ T := by subst hk'; omega
  have hexpImpl : (B + 1) * (d + 11) ^ k ≤ 2 ^ T :=
    calc (B + 1) * (d + 11) ^ k ≤ 2 ^ (L + 8 * (d + 3)) * 2 ^ ((d + 11) * k) :=
          Nat.mul_le_mul hB1 hE
      _ = 2 ^ (L + 8 * (d + 3) + (d + 11) * k) := by rw [← pow_add]
      _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hkT
  calc v ≤ (d + g + 2) ^ (d + 11) ^ k := hitImpl
    _ ≤ (2 ^ (B + 1)) ^ (d + 11) ^ k := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((B + 1) * (d + 11) ^ k) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hexpImpl

theorem mulLePow_11 (d n L : ℕ) (h : d + n + 2 ≤ L) : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
  calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma addLePow_18 (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

theorem addLePow_22 {Q G M : ℕ} (h : G ≤ 2 ^ 2 ^ M) : (Q + 1) * G ≤ (Q + 2) ^ 2 ^ 2 ^ M := by
  have h1 : 1 ≤ 2 ^ 2 ^ M := Nat.one_le_two_pow
  have h2 := addLePow_18 Q (2 ^ 2 ^ M - 1)
  rw [Nat.sub_add_cancel h1] at h2
  exact le_trans (Nat.mul_le_mul (Nat.le_succ _) h) h2

theorem mLePow (Q M : ℕ) : M ≤ (Q + 2) ^ 2 ^ 2 ^ M :=
  calc M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ 2 ^ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ (Q + 2) ^ 2 ^ 2 ^ M := Nat.pow_le_pow_left (show 2 ≤ Q + 2 by omega) _

end Arithmetic.RelativeForm.NumberFieldFinrankCondition_24
