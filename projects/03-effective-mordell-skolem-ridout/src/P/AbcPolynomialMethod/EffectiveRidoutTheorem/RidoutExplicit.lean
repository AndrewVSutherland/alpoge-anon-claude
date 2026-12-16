import P.AbcPolynomialMethod.EffectiveRidoutTheorem.ComputableCondition
import P.AbcPolynomialMethod.EffectiveRidoutTheorem.Poly

namespace Arithmetic.Roth

def ridoutExplicit (d t : ℕ) : ℕ := 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

theorem logNonneg_101 (f : Polynomial ℤ) : 0 ≤ Real.log (coefficientNorm f) := by
  rcases f.support.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [coefficientNorm, h]
  · refine Real.log_nonneg ((show (1 : ℝ) ≤ |(f.coeff i : ℝ)| by
      exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.1 hi)).trans ?_)
    exact Finset.single_le_sum (f := fun j => |(f.coeff j : ℝ)|) (fun j _ => abs_nonneg _) hi

theorem ridoutWith_3 {C C' : ℕ → ℕ → ℕ} (h : ∀ d t, 2 ≤ d → C d t ≤ C' d t) (hC : RidoutWith C) :
    RidoutWith C' := fun d t hd f hf hirr α hα S hS x y hx hy hxy hY =>
  hC d t hd f hf hirr α hα S hS x y hx hy hxy <| le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h d t hd)) (by
    have h₁ := logNonneg_101 f
    have h₂ : 0 ≤ logSum S := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith)) hY

theorem explicitConstantsFormPoly (d t : ℕ) : D.ExplicitConstantsFormImpl.Poly (d + t) 30 (arithmeticRoth_13 (logInProof_29 (d + 2) t) (d + 2) (arithmeticRoth_9 t) + 1) := by
  have differentiableOnEqExp : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hd : D.ExplicitConstantsFormImpl.Poly (d + t) 1 d := by rw [D.ExplicitConstantsFormImpl.Poly, pow_one]; omega
  have ht : D.ExplicitConstantsFormImpl.Poly (d + t) 1 t := by rw [D.ExplicitConstantsFormImpl.Poly, pow_one]; omega
  have hl : D.ExplicitConstantsFormImpl.Poly (d + t) 1 (Nat.log 2 (d + 2)) := by rw [D.ExplicitConstantsFormImpl.Poly, pow_one]; omega
  generalize d + t = y at hd ht hl ⊢
  delta arithmeticRoth_13 logInProof_29 arithmeticRoth_9
  apply D.ExplicitConstantsFormImpl.Poly.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.ExplicitConstantsFormImpl.Poly.add | apply D.ExplicitConstantsFormImpl.Poly.mul | apply D.ExplicitConstantsFormImpl.Poly.intermediateFieldGt
        | apply D.ExplicitConstantsFormImpl.Poly.pow | apply D.ExplicitConstantsFormImpl.ExpCondition_11.add | apply D.ExplicitConstantsFormImpl.ExpCondition_11.mul | apply D.ExplicitConstantsFormImpl.ExpCondition_11.intermediateFieldGt
        | apply D.ExplicitConstantsFormImpl.ExpCondition_11.pow | apply D.ExplicitConstantsFormImpl.Poly.eeInProof
        | exact D.ExplicitConstantsFormImpl.Poly.const 1 (by decide) | exact D.ExplicitConstantsFormImpl.Poly.const 3 (by decide)
        | exact D.ExplicitConstantsFormImpl.Poly.const 5 (by decide)
  decide

theorem logLePow_107 (d t : ℕ) : 2 ^ (2 * (logInProof_29 (d + 2) t - 1)) ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := by
  have hL : 2 ^ (Nat.log 2 (d + 2) + 1) ≤ 2 * d + 4 := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show d + 2 ≠ 0 by omega)
    omega
  have hn : 2 * (logInProof_29 (d + 2) t - 1) = (Nat.log 2 (d + 2) + 1) * (24 * (t + 1) ^ 2) + 2 := by
    have : logInProof_29 (d + 2) t - 1 = 12 * (Nat.log 2 (d + 2) + 1) * (t + 1) ^ 2 + 1 := by unfold logInProof_29; omega
    rw [this]
    ring
  rw [hn, pow_add 2, pow_mul 2, pow_add (2 * d + 4)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hL _) (Nat.pow_le_pow_left (by omega) _)

theorem explicitConstantsFormPoly_2 (d t : ℕ) : D.ExplicitConstantsFormImpl.Poly ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 30
    (factorialInProof_5 (2 * (logInProof_29 (d + 2) t - 1)) (arithmeticRoth_13 (logInProof_29 (d + 2) t) (d + 2) (arithmeticRoth_9 t))) := by
  rw [D.ExplicitConstantsFormImpl.Poly, factorialInProof_5]
  exact (((Nat.pow_le_pow_left (explicitConstantsFormPoly d t) _).trans
    (Nat.pow_le_pow_right (by positivity) (logLePow_107 d t))).trans_eq (pow_right_comm _ _ _)).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem ridoutExplicitBound (d t : ℕ) : logInProof_48 (factorialInProof_72 DepZMODTheory.sizeMvPolynomial) d t ≤ ridoutExplicit d t := by
  have differentiableOnEqExp : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hz : d + t + 2 ≤ (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) :=
    (pow_one (d + t + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))))
  have hOneIdentity_13 := explicitConstantsFormPoly_2 d t
  show D.ExplicitConstantsFormImpl.ExpCondition_11 ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 16000 _
  generalize (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) = z at hz hOneIdentity_13 ⊢
  have hd : D.ExplicitConstantsFormImpl.Poly z 1 d := by rw [D.ExplicitConstantsFormImpl.Poly, pow_one]; omega
  have ht : D.ExplicitConstantsFormImpl.Poly z 1 t := by rw [D.ExplicitConstantsFormImpl.Poly, pow_one]; omega
  have hl : D.ExplicitConstantsFormImpl.Poly z 1 (Nat.log 2 (d + 2)) := by rw [D.ExplicitConstantsFormImpl.Poly, pow_one]; omega
  delta logInProof_48 factorialInProof_72 arithmeticRoth_20 arithmeticRoth_10 DepZMODTheory.sizeMvPolynomial factorialInProof_37 factorialInProof_27 factorialInProof_9
  generalize factorialInProof_5 (2 * (logInProof_29 (d + 2) t - 1)) (arithmeticRoth_13 (logInProof_29 (d + 2) t) (d + 2) (arithmeticRoth_9 t)) = m at hOneIdentity_13 ⊢
  delta arithmeticRoth_12 arithmeticRoth_13 arithmeticRoth_23 arithmeticRoth_24 logInProof_29 arithmeticRoth_9
  apply D.ExplicitConstantsFormImpl.ExpCondition_11.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.ExplicitConstantsFormImpl.Poly.add | apply D.ExplicitConstantsFormImpl.Poly.mul | apply D.ExplicitConstantsFormImpl.Poly.intermediateFieldGt
        | apply D.ExplicitConstantsFormImpl.Poly.pow | apply D.ExplicitConstantsFormImpl.ExpCondition_11.add | apply D.ExplicitConstantsFormImpl.ExpCondition_11.mul | apply D.ExplicitConstantsFormImpl.ExpCondition_11.intermediateFieldGt
        | apply D.ExplicitConstantsFormImpl.ExpCondition_11.pow | apply D.ExplicitConstantsFormImpl.Poly.eeInProof
        | exact D.ExplicitConstantsFormImpl.Poly.const 1 (by decide) | exact D.ExplicitConstantsFormImpl.Poly.const 3 (by decide)
        | exact D.ExplicitConstantsFormImpl.Poly.const 5 (by decide)
  decide

theorem effectiveRidout : RidoutWith ridoutExplicit :=
  ridoutWith_3 (fun d t _ => ridoutExplicitBound d t) (factorialRidoutWith DepZMODTheory.cardCondition_18).2.2.2.1

end Arithmetic.Roth
