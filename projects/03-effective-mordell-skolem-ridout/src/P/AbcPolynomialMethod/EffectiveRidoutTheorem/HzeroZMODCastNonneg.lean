module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition

@[expose] public section

namespace Arithmetic.Roth

theorem hzeroZMODCastNonneg : ArithmeticRothCondition_48 := by
  intro d K e t₀ k κ β η s L M lieSubalgebraLieSpan G hzeroZMOD hs hzeroZMOD_2 hLe_63 hSupportMembership_2 hL hMNonneg hM ht₀ algebraMapInProof_179 hlu hG hκ
  have hAddEqHzeroZMOD : (0 : ℝ) < (K : ℝ) + e := by exact_mod_cast hzeroZMOD
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ht : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hT0Impl : (0 : ℝ) ≤ (t₀ : ℝ) - 2 := by linarith
  have hAddEqFieldSimp_5 : ((K : ℝ) + e) * s = 1 := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have expInProof_150 : (K : ℝ) * η ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hSupportMembership_2 hK0, mul_nonneg he0 hs0]
  have hMatrixBound : 0 ≤ -((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
      ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k := by
    nlinarith [mul_nonneg hT0Impl (mul_nonneg hs0 hd0Impl), sub_nonneg.2 hM, mul_nonneg hT0Impl (sub_nonneg.2 hLe_63)]
  have hCoeffEqCoeffMap : (1 + s) * ((K : ℝ) + e) * L = ((K : ℝ) + e + 1) * L := by linear_combination L * hAddEqFieldSimp_5
  have hMulEqMulLeMulOfNonnegLeft_6 : (K : ℝ) * ((1 - η) * L) ≤ K * lieSubalgebraLieSpan := mul_le_mul_of_nonneg_left hlu hK0
  have hG' : ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L) ≤ ((t₀ : ℝ) - 2) * G :=
    mul_le_mul_of_nonneg_left hG hT0Impl
  have key : (K : ℝ) * lieSubalgebraLieSpan + ((t₀ : ℝ) - 2) * G - ((1 + s) * ((K : ℝ) + e) * L -
      ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k) =
      L * (-((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
        ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k) +
      ((K : ℝ) * lieSubalgebraLieSpan - K * ((1 - η) * L)) + (((t₀ : ℝ) - 2) * G - ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L)) +
      (((K : ℝ) + e + 1) * L - (1 + s) * ((K : ℝ) + e) * L) := by
    ring
  nlinarith [mul_nonneg hL hMatrixBound]

end Arithmetic.Roth
