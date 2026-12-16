module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinLSeries.SumMapLeLogIffExpLeTheory

theorem sqrtBound_17 (d PosLinMonLinData DifferentiableCondition_2 hXIdentity_3 : ℝ) (hd : 1 ≤ d) (hValueNonneg_47 : 1 ≤ PosLinMonLinData) (hAddLeZ_2 : 1 ≤ DifferentiableCondition_2) (hValueNonneg_38 : 0 ≤ hXIdentity_3) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq locInProof_68 m hLogBound_58 : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + PosLinMonLinData * Real.log x →
      0 ≤ locInProof_68 → locInProof_68 ≤ DifferentiableCondition_2 * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 → 0 ≤ hLogBound_58 → hLogBound_58 ≤ hXIdentity_3 →
      m * (2 * lq * (1 + 2 * lq)) * (Real.sqrt (d * m * locInProof_68 + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1))) +
          hLogBound_58 * (2 * x ^ 2) * (x * Real.sqrt (2 * d * (x + 3 * lq + 1))) ≤ x ^ 5 := by
  have hd0Impl : 0 ≤ d := by linarith
  have hOfReal_2 : 0 ≤ PosLinMonLinData := by linarith
  have hSqrt_19 : 0 ≤ DifferentiableCondition_2 := by linarith
  set C : ℝ := 210 * PosLinMonLinData ^ 2 * (11 * d * DifferentiableCondition_2 + 22 * d * PosLinMonLinData) + 44 * d * PosLinMonLinData * hXIdentity_3 with hCdef
  have hC0Impl : 0 ≤ C := by positivity
  refine ⟨max 16 (C ^ 2 + 1), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx lq locInProof_68 m hLogBound_58 hLqNonneg hlq hLogEqLogNonneg_36 hLogEqLogLeSubOneOfPos_2 hm0 hm hLogEqLogNatCastNonneg_11 logInProof_156
  have hSubalgebraEqLeTrans_3 : 16 ≤ x := le_trans (le_max_left _ _) hx
  have hxC : C ^ 2 + 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨y, hy0, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_nonneg _, (Real.sq_sqrt (by linarith)).symm⟩
  have hy4Impl : 4 ≤ y := by nlinarith
  have hyCImpl : C ≤ y := by nlinarith
  have differentiableOnEqExp : Real.log (y ^ 2) ≤ 2 * y := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    push_cast
    linarith
  have hLogNonneg : 0 ≤ Real.log (y ^ 2) := Real.log_nonneg (by nlinarith)
  have hln2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hMulIdentity_406 : 1 ≤ PosLinMonLinData * y := by nlinarith
  have hq : lq ≤ 3 * PosLinMonLinData * y := by nlinarith
  have hZImpl : locInProof_68 ≤ 2 * DifferentiableCondition_2 * y := by nlinarith
  have subringIdentity_57 : m ≤ 5 * y ^ 4 := by
    have h1 : Real.log (y ^ 2) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
    have h2 : y ^ 2 * Real.log (y ^ 2) ^ 2 ≤ y ^ 2 * (4 * y ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hs1 : Real.sqrt (d * m * locInProof_68 + 1) ≤ 11 * d * DifferentiableCondition_2 * y ^ 3 := by
    have hA : d * m * locInProof_68 ≤ d * (5 * y ^ 4) * (2 * DifferentiableCondition_2 * y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left subringIdentity_57 hd0Impl) hZImpl hLogEqLogNonneg_36 (by positivity)
    have hMulEqOneLeMulOfOneLeOfOneLe_20 : 1 ≤ d * DifferentiableCondition_2 := one_le_mul_of_one_le_of_one_le hd hAddLeZ_2
    have hPowEqOneLePow_16 : 1 ≤ y ^ 5 := one_le_pow₀ (by linarith)
    have hP : 1 ≤ d * DifferentiableCondition_2 * y ^ 5 := one_le_mul_of_one_le_of_one_le hMulEqOneLeMulOfOneLeOfOneLe_20 hPowEqOneLePow_16
    have hQ : 1 ≤ 11 * d * DifferentiableCondition_2 * y := by
      have := one_le_mul_of_one_le_of_one_le hMulEqOneLeMulOfOneLeOfOneLe_20 (by linarith : (1 : ℝ) ≤ y)
      linarith
    have hR : 11 * (d * DifferentiableCondition_2 * y ^ 5) ≤ 11 * (d * DifferentiableCondition_2 * y ^ 5) * (11 * d * DifferentiableCondition_2 * y) :=
      le_mul_of_one_le_right (by positivity) hQ
    have hB : d * m * locInProof_68 + 1 ≤ (11 * d * DifferentiableCondition_2 * y ^ 3) ^ 2 := by linarith
    calc Real.sqrt (d * m * locInProof_68 + 1) ≤ Real.sqrt ((11 * d * DifferentiableCondition_2 * y ^ 3) ^ 2) := Real.sqrt_le_sqrt hB
      _ = 11 * d * DifferentiableCondition_2 * y ^ 3 := Real.sqrt_sq (by positivity)
  have hs2Impl : y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * PosLinMonLinData * y ^ 3 := by
    have hy2Impl : 1 ≤ y ^ 2 := by linarith
    have hyyImpl : y * 1 ≤ y * y := mul_le_mul_of_nonneg_left (by linarith) hy0
    have e1 : 1 * y ^ 2 ≤ PosLinMonLinData * y ^ 2 := mul_le_mul_of_nonneg_right hValueNonneg_47 (by positivity)
    have e2 : PosLinMonLinData * y ≤ PosLinMonLinData * (y * y) := mul_le_mul_of_nonneg_left (by linarith) hOfReal_2
    have hI : y ^ 2 + 3 * lq + 1 ≤ 11 * PosLinMonLinData * y ^ 2 := by linarith
    have h2 : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ 2 * d * (11 * PosLinMonLinData * y ^ 2) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    have hMulEqBy_221 : 1 ≤ 22 * d * PosLinMonLinData := by
      have := one_le_mul_of_one_le_of_one_le hd hValueNonneg_47
      linarith
    have h3 : 22 * d * PosLinMonLinData * y ^ 2 ≤ 22 * d * PosLinMonLinData * y ^ 2 * (22 * d * PosLinMonLinData) :=
      le_mul_of_one_le_right (by positivity) hMulEqBy_221
    have hB : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ (22 * d * PosLinMonLinData * y) ^ 2 := by linarith
    have hS : Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * PosLinMonLinData * y :=
      calc Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ Real.sqrt ((22 * d * PosLinMonLinData * y) ^ 2) :=
            Real.sqrt_le_sqrt hB
        _ = 22 * d * PosLinMonLinData * y := Real.sqrt_sq (by positivity)
    calc y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ y ^ 2 * (22 * d * PosLinMonLinData * y) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 22 * d * PosLinMonLinData * y ^ 3 := by ring
  have hS1 := Real.sqrt_nonneg (d * m * locInProof_68 + 1)
  have hS2 := Real.sqrt_nonneg (2 * d * (y ^ 2 + 3 * lq + 1))
  have hB1 : 2 * lq * (1 + 2 * lq) ≤ 2 * (3 * PosLinMonLinData * y) * (1 + 2 * (3 * PosLinMonLinData * y)) := by
    have h := mul_le_mul hq hq hLqNonneg (by positivity)
    linarith
  have hT := add_le_add hs1 hs2Impl
  have h1 : m * (2 * lq * (1 + 2 * lq)) ≤ 5 * y ^ 4 * (2 * (3 * PosLinMonLinData * y) * (1 + 2 * (3 * PosLinMonLinData * y))) :=
    mul_le_mul subringIdentity_57 hB1 (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hT (by positivity) (by positivity)
  have h3 : hLogBound_58 * (2 * (y ^ 2) ^ 2) * (y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1))) ≤
      hXIdentity_3 * (2 * (y ^ 2) ^ 2) * (22 * d * PosLinMonLinData * y ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right logInProof_156 (by positivity)) hs2Impl (by positivity) (by positivity)
  have hK : 0 ≤ 30 * PosLinMonLinData * y ^ 8 * (11 * d * DifferentiableCondition_2 + 22 * d * PosLinMonLinData) := by positivity
  have h7 : 1 + 6 * PosLinMonLinData * y ≤ 7 * PosLinMonLinData * y := by linarith
  have h4 : 5 * y ^ 4 * (2 * (3 * PosLinMonLinData * y) * (1 + 2 * (3 * PosLinMonLinData * y))) *
      (11 * d * DifferentiableCondition_2 * y ^ 3 + 22 * d * PosLinMonLinData * y ^ 3) ≤
      210 * PosLinMonLinData ^ 2 * (11 * d * DifferentiableCondition_2 + 22 * d * PosLinMonLinData) * y ^ 9 :=
    calc _ = 30 * PosLinMonLinData * y ^ 8 * (11 * d * DifferentiableCondition_2 + 22 * d * PosLinMonLinData) * (1 + 6 * PosLinMonLinData * y) := by ring
      _ ≤ 30 * PosLinMonLinData * y ^ 8 * (11 * d * DifferentiableCondition_2 + 22 * d * PosLinMonLinData) * (7 * PosLinMonLinData * y) :=
          mul_le_mul_of_nonneg_left h7 hK
      _ = _ := by ring
  have hy2 : 1 ≤ y ^ 2 := by linarith
  have h5 : hXIdentity_3 * (2 * (y ^ 2) ^ 2) * (22 * d * PosLinMonLinData * y ^ 3) ≤ 44 * d * PosLinMonLinData * hXIdentity_3 * y ^ 9 :=
    calc _ = 44 * d * PosLinMonLinData * hXIdentity_3 * y ^ 7 * 1 := by ring
      _ ≤ 44 * d * PosLinMonLinData * hXIdentity_3 * y ^ 7 * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = _ := by ring
  have h6Impl : C * y ^ 9 ≤ y * y ^ 9 := mul_le_mul_of_nonneg_right hyCImpl (by positivity)
  have h8Impl : (y ^ 2) ^ 5 = y * y ^ 9 := by ring
  have h9Impl : 210 * PosLinMonLinData ^ 2 * (11 * d * DifferentiableCondition_2 + 22 * d * PosLinMonLinData) * y ^ 9 + 44 * d * PosLinMonLinData * hXIdentity_3 * y ^ 9 = C * y ^ 9 := by
    rw [hCdef]; ring
  linarith

end ArtinLSeries.SumMapLeLogIffExpLeTheory

end
