import P.NumberFieldHouses.SlopeTwoReduction.NumberFieldLogCondition

open NumberField Module
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

namespace AffineOpensIdealSheafDataTheory

theorem logIdentity_44 (F : Type) [Field F] [NumberField F] :
    Real.log (finrankExp_3 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + cfInProof F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExp_3
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem valuePos_53 (F : Type) [Field F] [NumberField F] : 0 < finrankExp_3 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExp_3
  positivity

end AffineOpensIdealSheafDataTheory

open AffineOpensIdealSheafDataTheory in
theorem hmonoFinrank (h : NumberFieldLogCondition) : NumberFieldLogCondition_25 := by
  intro F _ _ B k J hk hJImpl
  obtain ⟨hb, hmono, -, hlowImpl, -⟩ := h F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (arithmeticAllDegreesForm_12 k) := Nat.cast_nonneg _
  have hq : (arithmeticAllDegreesForm_9 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (arithmeticAllDegreesForm_12 k) + 1) := by
    simp only [arithmeticAllDegreesForm_9, arithmeticAllDegreesForm_12]
    push_cast
    ring
  have hq1Impl : 100 * ((B (arithmeticAllDegreesForm_12 k) : ℝ) + 1) ≤ arithmeticAllDegreesForm_9 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (arithmeticAllDegreesForm_12 k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have hq2Impl : 100 * (k : ℝ) ≤ arithmeticAllDegreesForm_9 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have hQ1Impl : 1 ≤ arithmeticAllDegreesForm_9 B k := by
    have : (1 : ℝ) ≤ arithmeticAllDegreesForm_9 B k := by linarith
    exact_mod_cast this
  have hFinrank := hlowImpl (arithmeticAllDegreesForm_9 B k) 1 hQ1Impl
  rw [pow_one] at hFinrank
  have hab : 0 ≤ Real.log (finrank ℚ F) * cfInProof F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + cfInProof F ≤ (1 + Real.log (finrank ℚ F) + cfInProof F) := by
    nlinarith
  have hqPImpl : (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤ J := by
    linarith
  have realInProof_31 : 100 * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤
      (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ0Impl : 0 < J := by linarith
  have hμ := valuePos_53 F
  have hLogIdentity_23 := logIdentity_44 F
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLogEqBy_34 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * finrankExp_3 F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + cfInProof F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hL1Impl : Real.log (9 * finrankExp_3 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + cfInProof F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, hJ0Impl, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (cfInProof F) := Real.one_le_exp hb
    unfold finrankExp_3
    nlinarith
  · have hle : B (arithmeticAllDegreesForm_12 k) ≤ arithmeticAllDegreesForm_9 B k := by
      have : (B (arithmeticAllDegreesForm_12 k) : ℝ) ≤ arithmeticAllDegreesForm_9 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (arithmeticAllDegreesForm_12 k) : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤
        (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) ≤
        (arithmeticAllDegreesForm_9 B k : ℝ) * (1 + Real.log (finrank ℚ F) + cfInProof F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
