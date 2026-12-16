import P.AbcPolynomialMethod.TowerConstants.MonicConditionBelowCondition

namespace Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
open Arithmetic.BinaryForms

namespace MonicConditionCondition_5

theorem powBoundInProof_1399 {y : ℕ} (hy : 20 ≤ y) : (y ^ 2 + 10) * (y + 1) + 1 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h3 : 20 * n ^ 2 ≤ n ^ 3 := by
      have := Nat.mul_le_mul_right (n ^ 2) hn
      nlinarith [this]
    rw [h2]
    nlinarith [ih, hn, h3]

theorem addIdentity_382 (q t : ℕ) : monicCondition_2 q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [monicCondition_2, cardMaxCandidateOrder, MonicCondition.arithmeticMonicCondition, MonicCondition.arithmeticMonicCondition_3, MonicCondition.arithmeticMonicCondition_2, MonicCondition.arithmeticMonicCondition_4]
  ring

theorem maxCandidateOrderBound_2 (d : ℕ) {q : ℕ} (t : ℕ) (hq : 3 ≤ q) :
    maxCandidateOrder q t ≤ monicCondition d q t ∧ 20 ≤ monicCondition d q t := by
  have hl := addIdentity_382 q t
  have h1 : 6 * q * (t + 1) ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
    nlinarith [Nat.zero_le t, Nat.zero_le q]
  have h2 : 6 * 1 * 4 * 62 ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega)
  simp only [maxCandidateOrder, monicCondition, hl]
  omega

end MonicConditionCondition_5

theorem hydefHm : MonicConditionCondition_5 := by
  intro d q t hq hm
  obtain ⟨hr, hy⟩ := MonicConditionCondition_5.maxCandidateOrderBound_2 d t hq
  set y := monicCondition d q t with hydef
  have hd : d ≤ y := by simp only [hydef, monicCondition]; omega
  have hm' : monicConditionMonicCondition q t ≤ 2 ^ (y + 5) := by
    rw [pow_succ] at hm
    omega
  have hPolynomialIdentity_6 := MonicConditionCondition_5.powBoundInProof_1399 hy
  have hsq : maxCandidateOrder q t ^ 2 + 10 ≤ y ^ 2 + 10 := by
    have := Nat.pow_le_pow_left hr 2
    omega
  have hprodImpl : (maxCandidateOrder q t ^ 2 + 10) * (d + 1) ≤ (y ^ 2 + 10) * (y + 1) :=
    Nat.mul_le_mul hsq (by omega)
  have hshapeImpl : maxMaxCandidateOrder_2 d q t ≤ 2 ^ (y + 6) := by
    have h5 : 2 ^ (y + 5) = 2 ^ y * 32 := by rw [pow_add]; norm_num
    have h6Impl : 2 ^ (y + 6) = 2 ^ y * 64 := by rw [pow_add]; norm_num
    simp only [maxMaxCandidateOrder_2]
    omega
  calc maxMaxCandidateOrder_2 d q t ^ 4 ≤ (2 ^ (y + 6)) ^ 4 := Nat.pow_le_pow_left hshapeImpl 4
    _ = 2 ^ (4 * y + 24) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (4 * y + 40) := Nat.pow_le_pow_right (by norm_num) (by omega)

end Arithmetic.Variants.ExplicitInequalities.LtTwoPowSelfSubLeTheory.SubfieldWittVectorCondition
