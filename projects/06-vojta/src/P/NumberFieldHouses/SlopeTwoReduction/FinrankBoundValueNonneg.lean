import P.NumberFieldHouses.BinaryFormHouses.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.AllDegreesForm

private lemma expStrictBound_8 : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma logStrictBound_5 : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr expStrictBound_8

private lemma logStrictBound_4 : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [expStrictBound_8])

private lemma finrankBound_28 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof F := by
  unfold cfInProof
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma logIdentity_88 (F : Type) [Field F] [NumberField F] :
    logInProof_25 F = Real.log 6 + 2 * Real.log (finrank ℚ F) + cfInProof F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [finrankBound_28 F]
  unfold logInProof_25 finrankExp
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem finrankBoundValueNonneg : NumberFieldLogCondition_3 := by
  intro F _ _
  have hd := finrankBound_28 F
  have hL := valueNonneg_11 F
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hprodImpl : 0 ≤ Real.log (finrank ℚ F) * cfInProof F := mul_nonneg hLogEqBy hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold finrankExp
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp hL
    nlinarith
  · rw [logIdentity_88]
    unfold logFinrank_3
    nlinarith [logStrictBound_5]
  · unfold logFinrank_3
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hq1Impl : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) hq1Impl.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [logStrictBound_4, mul_nonneg hLogEqBy hlq]

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl
