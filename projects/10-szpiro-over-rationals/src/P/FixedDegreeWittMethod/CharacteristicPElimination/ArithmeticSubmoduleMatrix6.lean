module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat

@[expose] public section

namespace Arithmetic.WittVectorMethod.IntegerPointTransfer

theorem arithmeticEqLog_6 {x : ℤ} (h : 1 ≤ x) : Arithmetic.intLogHeight x = Real.log x := by
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast h
  unfold Arithmetic.intLogHeight
  rw [abs_of_pos (by linarith), max_eq_right hx]

theorem unfoldCastNegEq (x : ℤ) : Arithmetic.intLogHeight (-x) = Arithmetic.intLogHeight x := by
  unfold Arithmetic.intLogHeight
  push_cast
  rw [abs_neg]

theorem unfoldCastAbsEq (x : ℤ) : Arithmetic.intLogHeight |x| = Arithmetic.intLogHeight x := by
  unfold Arithmetic.intLogHeight
  push_cast
  rw [abs_abs]

theorem powEqMul_7 {d : ℤ} (hd : d ≠ 0) (E : ℕ) : Arithmetic.intLogHeight (d ^ E) = E * Arithmetic.intLogHeight d := by
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ |(d : ℝ)| ^ E := one_le_pow₀ h1
  unfold Arithmetic.intLogHeight
  push_cast
  rw [abs_pow, max_eq_right h1, max_eq_right h2, Real.log_pow]

theorem oneLeArithmetic_2 {m : ℤ} (hm : 1 ≤ m) {X : ℝ} (hX : 0 ≤ X) :
    ∃ n : ℤ, 1 ≤ n ∧ X ≤ Arithmetic.intLogHeight (1 + n * m) ∧ Arithmetic.intLogHeight (1 + n * m) ≤ X + Arithmetic.intLogHeight m + 2 ∧
      Arithmetic.intLogHeight n ≤ X + 1 := by
  set y := Real.exp X with hy
  have hy1 : 1 ≤ y := by have := Real.add_one_le_exp X; linarith
  have hN1 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hN2 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have he1 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have he2Impl : 3 ≤ Real.exp 2 := by have := Real.add_one_le_exp 2; linarith
  have hMultiplicityEqBy : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have realInProof_33 : (1 : ℝ) ≤ (⌈y⌉₊ : ℝ) := le_trans hy1 hN1
  have hNN : 1 ≤ ⌈y⌉₊ := by exact_mod_cast realInProof_33
  have hNZ : (1 : ℤ) ≤ (⌈y⌉₊ : ℤ) := by exact_mod_cast hNN
  have hvImpl : (1 : ℤ) ≤ 1 + (⌈y⌉₊ : ℤ) * m := by nlinarith
  refine ⟨⌈y⌉₊, hNZ, ?_, ?_, ?_⟩
  · rw [arithmeticEqLog_6 hvImpl]
    push_cast
    calc X = Real.log y := (Real.log_exp X).symm
      _ ≤ Real.log (1 + (⌈y⌉₊ : ℝ) * m) := Real.log_le_log (by linarith) (by nlinarith)
  · rw [arithmeticEqLog_6 hvImpl, arithmeticEqLog_6 hm]
    push_cast
    have ha : 1 + (⌈y⌉₊ : ℝ) * m ≤ (y + 2) * m := by nlinarith
    have hb : (y + 2) * m ≤ y * m * Real.exp 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hy1) (by linarith : (0 : ℝ) ≤ m),
        mul_nonneg (sub_nonneg.2 he2Impl) (mul_nonneg (by linarith : (0 : ℝ) ≤ y) (by linarith : (0 : ℝ) ≤ m))]
    have hc : 1 + (⌈y⌉₊ : ℝ) * m ≤ Real.exp (X + Real.log m + 2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
      linarith
    calc Real.log (1 + (⌈y⌉₊ : ℝ) * m) ≤ Real.log (Real.exp (X + Real.log m + 2)) :=
          Real.log_le_log (by nlinarith) hc
      _ = X + Real.log m + 2 := Real.log_exp _
  · rw [arithmeticEqLog_6 hNZ]
    push_cast
    have hc : (⌈y⌉₊ : ℝ) ≤ Real.exp (X + 1) := by
      rw [Real.exp_add]
      nlinarith [mul_nonneg (sub_nonneg.2 he1) (by linarith : (0 : ℝ) ≤ y)]
    calc Real.log (⌈y⌉₊ : ℝ) ≤ Real.log (Real.exp (X + 1)) := Real.log_le_log (by linarith) hc
      _ = X + 1 := Real.log_exp _

end Arithmetic.WittVectorMethod.IntegerPointTransfer

theorem Arithmetic.WittVectorMethod.IntegerPointTransfer.arithmeticSubmoduleMatrix_36 : Arithmetic.WittVectorMethod.IntegerPointTransfer.MvPolynomialTotalDegreeCondition_27 := by
  unfold Arithmetic.WittVectorMethod.IntegerPointTransfer.MvPolynomialTotalDegreeCondition_27
  intro d E X hd hX
  have hM : d ^ E ≠ 0 := pow_ne_zero E hd
  have hm : (1 : ℤ) ≤ |d ^ E| := Int.one_le_abs hM
  obtain ⟨n, hn, h1, h2, h3⟩ := Arithmetic.WittVectorMethod.IntegerPointTransfer.oneLeArithmetic_2 hm hX
  rw [Arithmetic.WittVectorMethod.IntegerPointTransfer.unfoldCastAbsEq, Arithmetic.WittVectorMethod.IntegerPointTransfer.powEqMul_7 hd] at h2
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · rw [abs_of_neg hneg] at h1 h2
    refine ⟨-n, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · have : 1 + -n * d ^ E = 1 + n * -d ^ E := by ring
      rw [this]; exact h1
    · have : 1 + -n * d ^ E = 1 + n * -d ^ E := by ring
      rw [this]; exact h2
    · rw [Arithmetic.WittVectorMethod.IntegerPointTransfer.unfoldCastNegEq]; exact h3
  · rw [abs_of_pos hpos] at h1 h2
    exact ⟨n, by nlinarith, h1, h2, h3⟩
