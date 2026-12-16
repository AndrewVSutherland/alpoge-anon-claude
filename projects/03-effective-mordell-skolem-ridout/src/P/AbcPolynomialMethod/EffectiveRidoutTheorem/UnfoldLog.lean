module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition

@[expose] public section

namespace Arithmetic.Roth
open MvPolynomial

private theorem logInProof_143 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : IsRothExponentAdmissible (logInProof_29 d t) d (2 + 5 / (6 * ((t : ℝ) + 1))) := by
  unfold IsRothExponentAdmissible
  have coefficientNormInProof : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hT0Impl : (t : ℝ) + 1 ≠ 0 := by linarith
  have hValueNonneg : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have hAddIdentity_60 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at hValueNonneg hAddIdentity_60 ⊢
  have hValueNonneg_22 : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have hq0Impl : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have hmxImpl : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have memComplSingletonIff_5 : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [memComplSingletonIff_5, le_div_iff₀ (by positivity)]
    nlinarith
  have hexpImpl : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have he2Impl : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hMultiplicityEqBy : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have hpmImpl : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) := pow_le_pow_left₀ hq0Impl hexpImpl _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [hMultiplicityEqBy]; linarith)
      _ ≤ 1 / 2 := he2Impl
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : logInProof_29 d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold logInProof_29
    ring
  have hpn : (1 - x) ^ logInProof_29 d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ logInProof_29 d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one hq0Impl (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg hq0Impl _) hpmImpl _
  have hd1Impl : (d : ℝ) * (1 - x) ^ logInProof_29 d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ logInProof_29 d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ logInProof_29 d t * (1 - x) ^ logInProof_29 d t)
      = ((2 + δ) ^ 2) ^ logInProof_29 d t * ((d : ℝ) * (1 - x) ^ logInProof_29 d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ logInProof_29 d t * 1 := mul_le_mul_of_nonneg_left hd1Impl (by positivity)
    _ = ((2 + δ) ^ 2) ^ logInProof_29 d t := mul_one _

private theorem addIdentity_703 (d t : ℕ) :
    (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 2 * (1 / (((arithmeticRoth_9 t : ℕ) : ℝ) + 1)) =
      (d : ℝ) - 2 - 2 * (1 / (2 * ((t : ℝ) + 1))) := by
  unfold arithmeticRoth_9
  push_cast
  have hT : (t : ℝ) + 1 ≠ 0 := by positivity
  have hT' : 12 * (t : ℝ) + 11 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem unfoldLog : SqrtConditionLogCondition := by
  intro C hT hS
  refine ⟨fun d t hd F hF => ?_, fun d t hd F hF => ?_⟩
  · unfold IsCoprimeLogCondition_2
    intro x y hxy hNeInProof hC
    have h := hT (logInProof_29 d t) d (arithmeticRoth_9 t) (by unfold logInProof_29; omega) hd _
      (Or.inl (logInProof_143 (by omega) t)) F hF x y hxy hNeInProof hC
    rw [← addIdentity_703 d t]
    exact h
  · unfold PrimeIsCoprimeCondition_2
    intro S hSp x y hxy hNeInProof hC
    have h := hS (logInProof_29 d t) d (arithmeticRoth_9 t) (by unfold logInProof_29; omega) hd _
      (Or.inl (logInProof_143 (by omega) t)) F hF S hSp x y hxy hNeInProof hC
    rw [← addIdentity_703 d t]
    exact h

end Arithmetic.Roth
