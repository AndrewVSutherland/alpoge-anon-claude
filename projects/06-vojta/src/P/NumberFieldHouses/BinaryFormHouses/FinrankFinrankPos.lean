import P.NumberFieldHouses.BinaryFormHouses.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.AllDegreesForm

namespace NumberFieldLogCondition_17

private lemma logLePow_66 (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have differentiableOnEqExp : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end NumberFieldLogCondition_17

theorem finrankFinrankPos_13 (hC : NumberFieldLogCondition_3) : NumberFieldLogCondition_17 := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, differentiableOnEqExp⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hLdNonneg : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := NumberFieldLogCondition_17.logLePow_66 q r hr
  have step1Impl : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold logFinrank_3
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have step2Impl : logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) ≤ logFinrank_3 F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : logFinrank_3 F * (100 * ((q : ℝ) + r) ^ 5) ≤ logFinrank_7 q r F H := by
    unfold logFinrank_7
    rw [show (1 + Real.log (finrank ℚ F) + cfInProof F) = logFinrank_3 F from rfl]
    nlinarith
  exact (differentiableOnEqExp q).trans (step1Impl.trans (step2Impl.trans step3))

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl
