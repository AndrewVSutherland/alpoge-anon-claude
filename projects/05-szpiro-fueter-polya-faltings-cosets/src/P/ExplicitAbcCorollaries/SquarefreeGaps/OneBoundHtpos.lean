module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.ArithmeticExplicitInequalities
public import P.ExplicitAbcCorollaries.SquarefreeGaps.IccFilter

@[expose] public section

noncomputable section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open SquarefreeConditionCondition_3

namespace SquarefreeConditionCondition_2

theorem oneBound_313 (c : ℕ → ℕ → ℕ) (k : ℕ) : 1 ≤ arithmeticExplicitInequalities_7 c k := by
  unfold arithmeticExplicitInequalities_7
  omega

theorem unfoldLe_16 (k : ℕ) : 10 ≤ arithmeticExplicitInequalities_22 k := by
  unfold arithmeticExplicitInequalities_22
  omega

theorem powBoundInProof_1272 (k : ℕ) : 5 * (20 * (60 * k : ℝ)) ^ k ≤ (arithmeticExplicitInequalities_6 k : ℝ) := by
  have h : (20 * (60 * k : ℝ)) = 1200 * k := by ring
  have hpos : (0 : ℝ) ≤ 2 * (arithmeticExplicitInequalities_22 k : ℝ) ^ k := by positivity
  unfold arithmeticExplicitInequalities_6
  push_cast
  rw [h]
  linarith

theorem powBoundInProof_1512 (k : ℕ) : 2 * (arithmeticExplicitInequalities_22 k : ℝ) ^ k ≤ (arithmeticExplicitInequalities_6 k : ℝ) := by
  have hpos : (0 : ℝ) ≤ 5 * (1200 * k : ℝ) ^ k := by positivity
  unfold arithmeticExplicitInequalities_6
  push_cast
  linarith

end SquarefreeConditionCondition_2

open SquarefreeConditionCondition_2 in
theorem oneBoundHtpos : SquarefreeConditionCondition_2 := by
  intro c hB squarefreeCondition_2 factorialInProof_190 hInv k hk x t hx ht
  have hx1 : 1 ≤ x := (oneBound_313 c k).trans hx
  rw [squarefreeEqIcc]
  have htposImpl : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  have hZeroLeLogHeightIdentity : (0 : ℝ) ≤ x := by positivity
  by_cases httImpl : arithmeticExplicitInequalities_22 k ≤ t
  · calc _ ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k :=
          iccFilterLePow squarefreeCondition_2 factorialInProof_190 hInv k (arithmeticExplicitInequalities_7 c k) (arithmeticExplicitInequalities_22 k) (hB k hk) x t hx hx1
            httImpl ((unfoldLe_16 k).trans httImpl)
      _ ≤ _ := by gcongr; exact powBoundInProof_1272 k
  · have hc : ((iccFilter_5 x t).card : ℝ) ≤ 2 * x := by
      exact_mod_cast iccFilterLeMul x t hx1
    have mulIdentity_19 : (t : ℝ) ^ k ≤ (arithmeticExplicitInequalities_22 k : ℝ) ^ k := by
      gcongr
      exact_mod_cast (by omega : t ≤ arithmeticExplicitInequalities_22 k)
    calc _ ≤ (2 * x : ℝ) := hc
      _ ≤ 2 * (arithmeticExplicitInequalities_22 k : ℝ) ^ k * x / (t : ℝ) ^ k := by
          rw [le_div_iff₀ htposImpl]
          nlinarith
      _ ≤ _ := by gcongr; exact powBoundInProof_1512 k

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
