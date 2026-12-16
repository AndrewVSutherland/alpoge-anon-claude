import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open NumberField Module
open Arithmetic.E.ConstantHAbcStatementCondition (traceEqMul mvPolynomialSupport_2 mvPolynomialSupport_3)

namespace LogDivLogPosTheory

theorem logBound_261 (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem pIdentity_8 (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have hClosedBallMembership : 0 < X := by nlinarith
  have h1 := logBound_261 X (2 * a) hClosedBallMembership (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem logLeX_2 (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have hClosedBallMembership : 0 < X := by nlinarith
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log hq0Impl hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := pIdentity_8 a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem logBound_141 (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ cfInProof F) :
    Real.log (3 + finrankExp_2 F) ≤ 4 * (1 + Real.log (finrank ℚ F) + cfInProof F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + finrankExp_2 F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F) := by
    unfold finrankExp_2
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have differentiableOnEqExp : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + finrankExp_2 F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)) :=
        Real.log_le_log (by unfold finrankExp_2; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + cfInProof F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + cfInProof F) := by linarith

end LogDivLogPosTheory

open LogDivLogPosTheory in
theorem logBound_183 : NumberFieldPrimeCondition_22 := by
  intro hT F _ _ k Q' q J hk hJImpl hq realInProof_60
  obtain ⟨hL0Impl, -, hB, hBc, -⟩ := hT F
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKBound_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1Impl
  have hAevalGtElim : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have hOneLePow : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have ha1Impl : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have hInrEqEval : a ^ 2 ≤ J := hOneLePow ▸ (hB _).trans hJImpl
  have hJ0Impl : 0 < J := by nlinarith
  have hscImpl : ((mvPolynomialSupport_2 k : ℕ) : ℝ) = 4 * k := by simp [mvPolynomialSupport_2]
  have hkH : ((traceEqMul k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [traceEqMul]
  have hBoundedDegreeIdentity : (mvPolynomialSupport_2 k : ℝ) * J = 4 * k * J := by rw [hscImpl]
  have hLogLeAbcStatement : J ≤ (mvPolynomialSupport_2 k : ℝ) * J := by rw [hBoundedDegreeIdentity]; nlinarith
  have hMulLeMulLeftIdentity : 4 * a ^ 2 ≤ (mvPolynomialSupport_2 k : ℝ) * J := by rw [hBoundedDegreeIdentity]; nlinarith
  have hq1Impl : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hmainImpl := logLeX_2 a ((mvPolynomialSupport_2 k : ℝ) * J) q (by nlinarith) hMulLeMulLeftIdentity hq realInProof_60
  have hAddIdentity_75 : (traceEqMul k : ℝ) * (Q' + 1) = a / 10 := by rw [hkH, ha]; ring
  refine ⟨hJ0Impl, hq1Impl, by rw [hAddIdentity_75]; exact hmainImpl, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle hq1Impl.le
        _ ≤ (mvPolynomialSupport_2 k : ℝ) * J := hmainImpl
        _ = 4 * k * J := hBoundedDegreeIdentity
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [mvPolynomialSupport_3, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle hq1Impl.le
      _ ≤ (mvPolynomialSupport_2 k : ℝ) * J := hmainImpl
  · have hr := logBound_141 F hL0Impl
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
    rw [hOneLePow, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have differentiableOnEqExp : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have hprodImpl : 1 + Real.log (finrank ℚ F) + cfInProof F ≤
        (1 + Real.log (finrank ℚ F) + cfInProof F) := by nlinarith
    have matrixInProof_965 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + cfInProof F := by linarith
    calc (Q' : ℝ) * Real.log (3 + finrankExp_2 F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + cfInProof F)) :=
          mul_le_mul_of_nonneg_left hr hAevalGtElim
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + cfInProof F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + cfInProof F) :=
          mul_le_mul matrixInProof_965 hprodImpl hS (by positivity)
      _ ≤ sizeMvPolynomial ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := hJImpl
      _ ≤ (mvPolynomialSupport_2 k : ℝ) * J := hLogLeAbcStatement

end Arithmetic.AllDegreesForm.WeightedHomogenization
