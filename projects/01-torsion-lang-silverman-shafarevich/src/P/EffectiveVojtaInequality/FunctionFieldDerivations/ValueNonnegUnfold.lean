import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticAllDegreesFormCondition

namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open NumberField Module

private theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof F := by
  unfold cfInProof
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem oneLeLog_9 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem valueNonnegUnfold : NumberFieldLogFinrankCondition := by
  intro F _ _
  have hd := oneLeLog_9 F
  have hD : 1 ≤ 1 + cfInProof F := by linarith [valueNonneg_11 F]
  refine ⟨by simp [logFinrank, cfInProof_2], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold logFinrank
    linarith [one_le_pow₀ (n := B) hd]
  · unfold sizeMvPolynomial logFinrank
    ring
  · unfold logFinrank
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end Arithmetic.AllDegreesForm.UniformVojtaSteps
