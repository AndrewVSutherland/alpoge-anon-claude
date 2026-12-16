module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LocalResolutionDataIndex

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisSqrtTheory.LogSqrtOneLeSqrtTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 400000 in
theorem logBound_376 (a e C d : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) (hC : 0 ≤ C) (hd : 0 ≤ d) :
    ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      (x * Real.log x ^ 2 + 1) ^ 2 * Real.sqrt (2 * C * x ^ 2 * Real.log x) * d * (3 + 3 * e * Real.log x) *
          (Real.sqrt 2 * x ^ (-(a + 30) / 2)) ≤ x ^ (-8 : ℝ) / 8 ∧
      (x * Real.log x ^ 2 + 1) * Real.sqrt (2 * C * x ^ 2 * Real.log x) * d * x ^ (-120 : ℝ) ≤ x ^ (-8 : ℝ) / 8 ∧
      x ^ (-80 : ℝ) ≤ x ^ (-8 : ℝ) / 8 := by
  set K₁ : ℝ := 50 * (4 * C + 1) * d * (3 + 6 * e) with hK₁
  set K₂ : ℝ := 5 * (4 * C + 1) * d with hK₂
  refine ⟨max 8 (max (8 * K₁) (8 * K₂)), le_trans (by norm_num) (le_max_left _ _), fun x hx => ?_⟩
  have hSubalgebraEqPowNonneg : 8 ≤ x := le_trans (le_max_left _ _) hx
  have hMulEqLeTrans_17 : 8 * K₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hMulEqLeTrans_13 : 8 * K₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxneImpl : x ≠ 0 := hx0.ne'
  have hSumNonnegIdentity_3 : 0 ≤ K₁ := by rw [hK₁]; have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 50 * (4 * C + 1)) hd) (by linarith : (0 : ℝ) ≤ 3 + 6 * e); linarith
  have hCastNonnegIdentity_19 : 0 ≤ K₂ := by rw [hK₂]; exact mul_nonneg (by linarith) hd
  set s := Real.sqrt x with hs
  have hs2Impl : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hx1
  have hsx : s ≤ x := by
    have := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ s)
    rw [← hs2Impl, sq]; linarith
  have hs0 : 0 ≤ s := by linarith
  set submoduleInProof_23 := Real.log x with hAddLeL
  have hL0Impl : 0 ≤ submoduleInProof_23 := Real.log_nonneg hx1
  have hL : submoduleInProof_23 ≤ 2 * s := by
    have h1 : Real.log s = submoduleInProof_23 / 2 := by rw [hs, Real.log_sqrt hx0.le]
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
    linarith
  have hp : ∀ n : ℕ, x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := fun n => by rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
  have h8Impl : x ^ (-8 : ℝ) = (x ^ 8)⁻¹ := by rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, hp]
  have h120 : x ^ (-120 : ℝ) = (x ^ 120)⁻¹ := by rw [show (-120 : ℝ) = -((120 : ℕ) : ℝ) by norm_num, hp]
  have h80 : x ^ (-80 : ℝ) = (x ^ 80)⁻¹ := by rw [show (-80 : ℝ) = -((80 : ℕ) : ℝ) by norm_num, hp]
  have hPowEqBy_744 : x ^ (-(a + 30) / 2) ≤ (x ^ 15)⁻¹ := by
    rw [← hp 15]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hrp : 0 ≤ x ^ (-(a + 30) / 2) := Real.rpow_nonneg hx0.le _
  have hA0Impl : 0 ≤ x * submoduleInProof_23 ^ 2 + 1 := by have := mul_nonneg hx0.le (sq_nonneg submoduleInProof_23); linarith
  have hA : x * submoduleInProof_23 ^ 2 + 1 ≤ 5 * x ^ 2 := by
    have h1 : submoduleInProof_23 ^ 2 ≤ 4 * x := by
      have := pow_le_pow_left₀ hL0Impl hL 2
      rw [mul_pow, hs2Impl] at this; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
    have h3 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
    linarith
  have hB0 : 0 ≤ x * ((4 * C + 1) * s) := mul_nonneg hx0.le (mul_nonneg (by linarith) hs0)
  have hB : Real.sqrt (2 * C * x ^ 2 * submoduleInProof_23) ≤ x * ((4 * C + 1) * s) := by
    rw [show 2 * C * x ^ 2 * submoduleInProof_23 = x ^ 2 * (2 * C * submoduleInProof_23) by ring, Real.sqrt_mul (sq_nonneg x),
      Real.sqrt_sq hx0.le]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    have hz : 2 * C * submoduleInProof_23 ≤ ((4 * C + 1) * s) ^ 2 := by
      have h1 : 2 * C * submoduleInProof_23 ≤ 4 * C * s := by
        have := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ 2 * C); linarith
      have hy : 1 ≤ (4 * C + 1) * s := one_le_mul_of_one_le_of_one_le (by linarith) hs1
      have h2 : (4 * C + 1) * s ≤ ((4 * C + 1) * s) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ (4 * C + 1) * s)
        rw [sq]; linarith
      have h3 : 0 ≤ C * s := mul_nonneg hC hs0
      linarith
    calc Real.sqrt (2 * C * submoduleInProof_23) ≤ Real.sqrt (((4 * C + 1) * s) ^ 2) := Real.sqrt_le_sqrt hz
      _ = (4 * C + 1) * s := Real.sqrt_sq (mul_nonneg (by linarith) hs0)
  have hE0 : 0 ≤ 3 + 3 * e * submoduleInProof_23 := by have := mul_nonneg he hL0Impl; linarith
  have hE : 3 + 3 * e * submoduleInProof_23 ≤ (3 + 6 * e) * s := by linarith [mul_le_mul_of_nonneg_left hL he]
  have hq : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)).trans (le_of_eq (Real.sqrt_sq (by norm_num)))
  have hSqrtEqMulNonneg : 0 ≤ Real.sqrt (2 * C * x ^ 2 * submoduleInProof_23) := Real.sqrt_nonneg _
  have hx2 : 0 ≤ (5 * x ^ 2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have s1 : (x * submoduleInProof_23 ^ 2 + 1) ^ 2 ≤ (5 * x ^ 2) ^ 2 := pow_le_pow_left₀ hA0Impl hA 2
    have s2 := mul_le_mul s1 hB hSqrtEqMulNonneg (by positivity)
    have s3Impl := mul_le_mul_of_nonneg_right s2 hd
    have s4Impl := mul_le_mul s3Impl hE hE0 (mul_nonneg (mul_nonneg (by positivity) hB0) hd)
    have cardGt := mul_le_mul hq hPowEqBy_744 hrp (by norm_num)
    have synthInstanceCheckSynthOrder := mul_le_mul s4Impl cardGt (mul_nonneg (Real.sqrt_nonneg 2) hrp)
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hB0) hd) (mul_nonneg (by linarith) hs0))
    have e0 : (5 * x ^ 2) ^ 2 * (x * ((4 * C + 1) * s)) * d * ((3 + 6 * e) * s) * (2 * (x ^ 15)⁻¹) =
        K₁ * x ^ 5 * s ^ 2 * (x ^ 15)⁻¹ := by rw [hK₁]; ring
    refine synthInstanceCheckSynthOrder.trans (le_of_eq_of_le e0 ?_)
    rw [hs2Impl, h8Impl]
    have e1 : K₁ * x ^ 5 * x * (x ^ 15)⁻¹ = K₁ * (x ^ 9)⁻¹ := by field_simp
    have e2 : (x ^ 8)⁻¹ / 8 = x * (x ^ 9)⁻¹ / 8 := by field_simp
    rw [e1, e2]
    have t0 : 0 ≤ (x ^ 9)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right hMulEqLeTrans_17 t0
    linarith
  · have s2 := mul_le_mul hA hB hSqrtEqMulNonneg hx2
    have s3Impl := mul_le_mul_of_nonneg_right s2 hd
    rw [h120, h8Impl]
    have t0 : 0 ≤ (x ^ 120)⁻¹ := by positivity
    have s4Impl := mul_le_mul_of_nonneg_right s3Impl t0
    refine s4Impl.trans ?_
    have e1 : 5 * x ^ 2 * (x * ((4 * C + 1) * s)) * d * (x ^ 120)⁻¹ = K₂ * x ^ 3 * s * (x ^ 120)⁻¹ := by
      rw [hK₂]; ring
    have e2 : (x ^ 8)⁻¹ / 8 = x ^ 112 * (x ^ 120)⁻¹ / 8 := by field_simp
    rw [e1, e2]
    have k1Impl : K₂ * x ^ 3 * s * (x ^ 120)⁻¹ ≤ K₂ * x ^ 3 * x * (x ^ 120)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsx (mul_nonneg hCastNonnegIdentity_19 (pow_nonneg hx0.le 3))) t0
    have k2Impl : K₂ * (x ^ 4 * (x ^ 120)⁻¹) ≤ x / 8 * (x ^ 4 * (x ^ 120)⁻¹) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have k3 : x ^ 5 ≤ x ^ 112 := pow_le_pow_right₀ hx1 (by norm_num)
    have k4 := mul_le_mul_of_nonneg_right k3 t0
    have k5 : K₂ * x ^ 3 * x * (x ^ 120)⁻¹ = K₂ * (x ^ 4 * (x ^ 120)⁻¹) := by ring
    have k6 : x / 8 * (x ^ 4 * (x ^ 120)⁻¹) = x ^ 5 * (x ^ 120)⁻¹ / 8 := by ring
    linarith
  · rw [h80, h8Impl]
    have e3Impl : (x ^ 8)⁻¹ / 8 = x ^ 72 * (x ^ 80)⁻¹ / 8 := by field_simp
    have k : 8 ≤ x ^ 72 := le_trans hSubalgebraEqPowNonneg (by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 72 by norm_num))
    have t0 : 0 ≤ (x ^ 80)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right k t0
    rw [e3Impl]
    linarith

end ArtinLSeries.IsGaloisSqrtTheory.LogSqrtOneLeSqrtTheory

end
