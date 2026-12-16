import P.NumberFieldHouses.SlopeTwoReduction.SlopeOneExplicit2
import P.NumberFieldHouses.SlopeTwoReduction.Below
import P.NumberFieldHouses.SlopeTwoReduction.BirationalData
import P.NumberFieldHouses.RestrictionOfScalars.InequalityFixedDegree

namespace Arithmetic.Flat.One
open E.LamIdentityAbcStatementCondition Arithmetic.AllDegreesForm.KeepKeepData BinaryForms BinaryForms.MonicCondition
open SubIffFamCondition_2 (belowInProof_4)
open TowerConstantsImpl (belowInProof_3)

def orderCount (t : ℕ) : ℕ :=
  arithmeticFlat (arithmeticFlat_3 (order (t + 1)) (7 * countImpl (t + 1))) (transcendentalEqFinrank (t + 1)) + orderMatrixIdentity t

theorem orderLeBelow (coeff : OrderCondition_4) {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    maxConstantFamily (order (t + 1)) ≤ 2 ^ (3 * l + 83) ∧ BelowInProof 0 (36 * l + 754) 10 (orderCount t) := by
  have mvPolynomialSubring : arithmeticMonicCondition 3 = 61 := rfl
  have el : cardMaxCandidateOrder 61 3 (t + 1) = l := by rw [cardMaxCandidateOrder, ← hl]; ring
  have hr₂ : 2 * maxCandidateOrder 3 (t + 1) ≤ l := by rw [maxCandidateOrder]; omega
  have hy : 20 ≤ l := by omega
  have D : BelowInProof 0 (36 * l + 754) 0 (orderMatrixIdentity t) :=
    belowInProof ((coeff t).trans (Nat.pow_le_pow_right two_pos (show _ ≤ 36 * l + 754 by omega)))
  rw [orderCount, arithmeticFlat, countImpl, transcendentalEqFinrank, order, computableGt_3, cellInProof, mvPolynomialSubring, el]
  clear hl el
  generalize maxCandidateOrder 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @belowBelow 0 l hy
  have n₁ := @belowBelow 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, BelowInProof 0 l c x → c ≤ 60 → BelowInProof 0 (2 * l + 60) 0 x := fun h hc => belowInProof_4 h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : BelowInProof 0 l 0 l := belowInProof Nat.lt_two_pow_self.le
  have R : BelowInProof 0 l 0 r := L.lamInProof_2 hr
  have m0 : 2 * sizeDepthFactorial 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [sizeDepthFactorial, arithmeticMonicCondition_2, pow_succ]
    omega
  have M : BelowInProof 0 l 11 (sizeDepthFactorial 3 l + 1) := (belowInProof (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * sizeDepthFactorial 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : BelowInProof 0 (2 * l + 60) 0 (factorialInProof_7 3 l) := belowInProof_4 (belowInProof_3
    ((((n₀ 2).mul (T.mul (L.add (n₀ (arithmeticMonicCondition_3 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30) (by decide)) S)
    (by omega)
  have C : BelowInProof 0 l 22 (submoduleMaxBeta_4 61 l (sizeDepthFactorial 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : BelowInProof 0 (2 * l + 60) 20 (arithmeticFlat_2 (20 * r ^ 2 * submoduleMaxBeta_4 61 l (sizeDepthFactorial 3 l) + factorialInProof_7 3 l)) :=
    ((n₁ 1000).mul (((up (((n₀ 20).mul (R.pow 2)).mul C) (by decide)).add κ).pow 4)).mono (by decide)
  have depth : sizeDepthFactorial 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : 7 * max (10 * r ^ 2) (sizeDepthFactorial 3 l + 1) ≤ 2 ^ (2 * (l + 9) + 6) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    refine (Nat.mul_le_mul (show 7 ≤ 2 ^ 3 by norm_num) (max_le (by rw [pow_add]; omega) depth)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have B := belowInProof_4 (belowInProof_15 (x := l + 9) (by omega) (Nat.succ_pos _) depth shape
    ((belowInProof_4 Z (by omega)).mono (by decide))) (show _ ≤ 36 * l + 754 by omega)
  have n₂ := @belowBelow 0 (36 * l + 754) (by omega)
  exact ⟨(powBoundInProof_146 (Nat.succ_pos _) depth).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((((n₂ 100).mul (belowInProof_4 Z (by omega))).mul (B.add (n₂ 1))).pow 2).add D).mono (by decide)⟩

theorem slopeOneExplicit (coeff : OrderCondition_4)
    (h : SlopeOneWith orderMatrixIdentity orderCount fun t => maxConstantFamily (order (t + 1))) : SlopeOneExplicit := by
  intro t F _ _ x h₀ h₁
  obtain ⟨e, c⟩ := orderLeBelow coeff (t := t) rfl
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have metricStrictBound : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F :=
    div_nonneg ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)
  have c' : orderCount t ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) := le_trans c (Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right two_pos (show 36 * (1488 * (t + 2)) + 754 + 10 ≤ _ by omega)))
  exact (h t F x h₀ h₁).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (coeff t)) metricStrictBound))
    (mul_le_mul (Nat.cast_le.2 c') (pow_le_pow_right₀ one (e.trans (Nat.pow_le_pow_right two_pos (by omega))))
      (pow_nonneg (zero_le_one.trans one) _) (Nat.cast_nonneg _)))

theorem allDegreesFormBoundedDegree_2 (h : SlopeOneExplicit) : AllDegreesForm.BoundedDegree.InequalityFixedDegree := fun t F _ _ x h₀ h₁ => by
  have le : 2 ^ (2 ^ 13 * (t + 2)) ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (le_trans (by omega) Nat.lt_two_pow_self.le)
  refine (h t F x h₀ h₁).trans ?_
  rw [mul_add, ← add_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (div_nonneg
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)))) le_rfl

end Arithmetic.Flat.One
