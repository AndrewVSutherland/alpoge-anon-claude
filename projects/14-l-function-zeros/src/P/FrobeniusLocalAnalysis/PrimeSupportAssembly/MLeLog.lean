module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinLSeries.SqrtEqZeroOfNonposLogSqrtTheory

theorem xLeY_4 {u v : ℝ} (hvImpl : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < u + v)]

theorem sqrtLeV {t v : ℝ} (hvImpl : 0 ≤ v) (h : t ≤ v ^ 2) : Real.sqrt t ≤ v := by
  by_cases ht : 0 ≤ t
  · exact xLeY_4 hvImpl (by rw [Real.sq_sqrt ht]; exact h)
  · rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 ht).le]; exact hvImpl

theorem sqrtBound_8 {t I x S : ℝ} (hI : 0 ≤ I) (hx : 0 ≤ x) (h : t ≤ I * (x ^ 2 * S)) :
    Real.sqrt t ≤ Real.sqrt I * (x * Real.sqrt S) := by
  have e : Real.sqrt I * (x * Real.sqrt S) = Real.sqrt (I * (x ^ 2 * S)) := by
    rw [Real.sqrt_mul hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  rw [e]
  exact Real.sqrt_le_sqrt h

theorem logLeSqrt_5 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_sqrt hx.le
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  linarith

theorem logLePow_70 {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := logLeSqrt_5 (by linarith : (0 : ℝ) < x)
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  nlinarith [pow_le_pow_left₀ h0 h1 2]

theorem mLeLog (d PosLinMonLinData DifferentiableCondition_2 : ℝ) (hd : 0 ≤ d) (hValueNonneg_47 : 0 ≤ PosLinMonLinData) (hAddLeZ_2 : 0 ≤ DifferentiableCondition_2) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq locInProof_68 m : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + PosLinMonLinData * Real.log x →
      0 ≤ locInProof_68 → locInProof_68 ≤ DifferentiableCondition_2 * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 →
      Real.sqrt (d * m * locInProof_68 + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 ∧
        2 * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x := by
  have hDLtQ := mul_nonneg hd hValueNonneg_47
  have cardinalInProof_2 := mul_nonneg hd hAddLeZ_2
  refine ⟨8 * d * (5 + 3 * PosLinMonLinData) + 4 * (5 * d * DifferentiableCondition_2 + 1) + 1, by nlinarith, ?_⟩
  intro x hx lq locInProof_68 m hLqNonneg hlq hLogEqLogNonneg_36 hLogEqLogLeSubOneOfPos_2 hm0 hm
  have hx1 : 1 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hLogLeLx : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hl2Impl : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hLogIdentity_15 : lq ≤ 1 + PosLinMonLinData * x := by have := mul_le_mul_of_nonneg_left hLogLeLx hValueNonneg_47; linarith
  have hS1 : x + 3 * lq + 1 ≤ (5 + 3 * PosLinMonLinData) * x := by nlinarith
  have hSubalgebraEqPowNonneg : 8 * d * (5 + 3 * PosLinMonLinData) ≤ x := by nlinarith
  have hxZImpl : 4 * (5 * d * DifferentiableCondition_2 + 1) ≤ x := by nlinarith
  have hS : 4 * (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 := by
    have h1 : 2 * d * (x + 3 * lq + 1) ≤ 2 * d * ((5 + 3 * PosLinMonLinData) * x) :=
      mul_le_mul_of_nonneg_left hS1 (by linarith)
    have h2 : 8 * d * (5 + 3 * PosLinMonLinData) * x ≤ x * x := mul_le_mul_of_nonneg_right hSubalgebraEqPowNonneg hx0.le
    nlinarith
  have hsS : 2 * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x := by
    have : Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x / 2 := sqrtLeV (by linarith) (by nlinarith)
    linarith
  refine ⟨?_, hsS⟩
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have hDvdIdentity : m ≤ 5 * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (logLePow_70 hx1) hx0.le
    nlinarith
  have hMulEqLeTrans_14 : locInProof_68 ≤ DifferentiableCondition_2 * x := le_trans hLogEqLogLeSubOneOfPos_2 (mul_le_mul_of_nonneg_left hLogLeLx hAddLeZ_2)
  have hR : d * m * locInProof_68 + 1 ≤ (x ^ 2 / 2) ^ 2 := by
    have h1 : d * m * locInProof_68 ≤ d * (5 * x ^ 2) * (DifferentiableCondition_2 * x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hDvdIdentity hd) hMulEqLeTrans_14 hLogEqLogNonneg_36 (mul_nonneg hd (by positivity))
    have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
    have h2 : 4 * (5 * d * DifferentiableCondition_2 + 1) * x ^ 3 ≤ x * x ^ 3 :=
      mul_le_mul_of_nonneg_right hxZImpl (pow_nonneg hx0.le 3)
    nlinarith
  have hInsertNotMem : Real.sqrt (d * m * locInProof_68 + 1) ≤ x ^ 2 / 2 := sqrtLeV (by positivity) hR
  have hxS : x * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hsS hx0.le
    nlinarith
  linarith

end ArtinLSeries.SqrtEqZeroOfNonposLogSqrtTheory

end
