module
public import P.EffectiveHeightBounds.FormHeights.AlgebraMap3
public import P.EffectiveHeightBounds.FormHeights.FinrankCastPos
public import P.EffectiveHeightBounds.FormHeights.UnfoldLogNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem evalCoeffInProof : NumberFieldPolynomialCondition_18 := by
  intro K _ _ e P hP k
  set x : Fin (e + 1) → ℤ := fun j => k ^ (j : ℕ) with hx
  have hx0 : x ≠ 0 := fun h => by simpa [hx] using congrFun h 0
  have hsum : P.eval (k : K) = ∑ j : Fin (e + 1), P.coeff j * ((x j : ℤ) : K) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [hx, Int.cast_pow]
    exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * (k : K) ^ i) (e + 1)).symm
  have hCombIdentity : formHeight ![P.eval (k : K)] ≤
      formHeight (fun j : Fin (e + 1) => P.coeff j) + Real.log (((e + 1 : ℕ) : ℝ) * arithmeticRoth_4 x) := by
    rw [hsum]
    exact finrankCastPos_5 K (e + 1) _ x hx0
  have hk : 0 ≤ |(k : ℝ)| := abs_nonneg _
  have hsup : arithmeticRoth_4 x ≤ (|(k : ℝ)| + 1) ^ e := by
    unfold arithmeticRoth_4
    refine ciSup_le fun j => ?_
    simp only [hx, Int.cast_pow, abs_pow]
    calc |(k : ℝ)| ^ (j : ℕ) ≤ (|(k : ℝ)| + 1) ^ (j : ℕ) := pow_le_pow_left₀ hk (by linarith) _
      _ ≤ (|(k : ℝ)| + 1) ^ e := pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp j.isLt)
  have hFinitePlaceIdentity_3 : 1 ≤ arithmeticRoth_4 x := oneBound_181 x hx0
  have differentiableOnEqExp : Real.log (((e + 1 : ℕ) : ℝ) * arithmeticRoth_4 x) ≤
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1) := by
    have he : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) := by positivity
    have h1 : Real.log (arithmeticRoth_4 x) ≤ Real.log ((|(k : ℝ)| + 1) ^ e) :=
      Real.log_le_log (by linarith) hsup
    rw [Real.log_pow] at h1
    rw [Real.log_mul he.ne' (by linarith)]
    push_cast
    linarith
  linarith

end Arithmetic.Roth.Subspace
