import P.NumberFieldAbc.DenominatorBounds.NumberFieldLogCondition

namespace Arithmetic.AllDegreesForm
open NumberField Module

theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof F := by
  unfold cfInProof
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem oneLeLog_9 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem valueNonnegUnfold_2 : NumberFieldLogCondition := by
  intro F _ _
  have h1 := oneLeLog_9 F
  have h0 := valueNonneg_11 F
  unfold sizeMvPolynomial
  refine ⟨h0, fun B B' h => by gcongr, fun B => ?_, fun B c hc => by gcongr, fun B c => ?_⟩
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [one_le_pow₀ (n := B) h1])
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have := Nat.le_mul_of_pos_left B hc
      rw [Nat.cast_mul, mul_assoc]
      gcongr

end Arithmetic.AllDegreesForm
